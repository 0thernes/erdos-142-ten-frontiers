"""Check the public contract and the refutations. Run with Python 3.10 or later."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(value, reason):
    if not value:
        raise ValueError(reason)


def read(name):
    return (ROOT / name).read_text(encoding="utf8")


def reports(output):
    """Parse every line, including wrapped lists. Do not ignore unexpected output."""
    result = {}
    for row in re.sub(r"\n +", " ", output.strip()).splitlines():
        match = re.fullmatch(
            r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", row
        )
        require(match, f"Malformed Lean report {row!r}")
        name, axioms = match.groups()
        require(name not in result, f"Duplicate declaration {name}")
        deps = {a.strip() for a in axioms.split(",")} if axioms else set()
        require(deps <= ALLOWED, f"Unexpected axioms for {name} {deps - ALLOWED}")
        result[name] = deps
    return result


def check_metadata():
    version = read("VERSION").strip()
    for filename, prefix in [("CITATION.cff", "version:"), ("lakefile.toml", "version ="),
                             ("formalization.yaml", "release_version:")]:
        require(f'{prefix} "{version}"' in read(filename).splitlines(), f"Version mismatch in {filename}")
    config = json.loads(read("comparator.json"))
    names = config["theorem_names"]
    require(len(names) == len(set(names)) == 6, "Expected six distinct Palomar statements")
    require(set(config["permitted_axioms"]) == ALLOWED, "Unexpected comparator axiom policy")
    challenge = read("PalomarChallenge.lean")
    require(not re.search(r"(?m)^\s*(?:public )?import\b", challenge), "Challenge import")
    require(challenge.count(":= by sorry") == 6, "Expected six challenge placeholders")
    require(["TenFrontiers.Palomar." + n for n in re.findall(r"(?m)^theorem (\w+)", challenge)] == names,
            "Challenge statements differ from the comparator list")
    snapshot = reports(read("AXIOMS.txt"))
    queries = re.findall(r"(?m)^#print axioms (.+)$", read("VerifyAxioms.lean"))
    require(len(queries) == len(snapshot) == 211 and set(queries) == set(snapshot),
            "Expected exactly 211 distinct reports matching VerifyAxioms.lean")
    for i, name in enumerate(names):
        expected = ALLOWED - {"Classical.choice"} if i < 2 else ALLOWED
        require(snapshot.get(name) == expected, f"Check the published dependencies for {name}")
    data = ROOT / "capacity27_record"
    hashes = read("capacity27_record/SHA256SUMS.txt").splitlines()
    files = {p.name for p in data.iterdir() if p.suffix in {".lean", ".py", ".md", ".pdf", ".tex", ".txt"}}
    files.remove("SHA256SUMS.txt")
    for row in hashes:
        digest, filename = row.split("  ")
        require(filename in files, f"Unexpected or duplicate checksum {filename}")
        files.remove(filename)
        require(hashlib.sha256((data / filename).read_bytes()).hexdigest() == digest,
                f"Checksum mismatch {filename}")
    require(not files and len(hashes) == 11, f"Check the 11-file manuscript manifest {files}")
    require(len(reports(read("capacity27_record/AXIOMS.txt"))) == 27,
            "Expected 27 reports for the 27-step construction")
    print(f"Edition {version}. Six comparator statements, 211 listed reports, 11 cap-set file hashes.")


def lean(*args):
    cmd = ["lake", "env", "lean", "-j1", "-DwarningAsError=true", *args]
    p = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, encoding="utf8")
    if p.stderr:
        print(p.stderr, file=sys.stderr)
    if p.returncode:
        raise RuntimeError(f"{cmd!r} failed with code {p.returncode}\n{p.stdout}")
    return p.stdout


def replay():
    actual = lean("VerifyAxioms.lean")
    require(actual == read("AXIOMS.txt"), "AXIOMS.txt differs from Lean output")
    subprocess.run(["lake", "env", sys.executable, "-I", "-B", "Falsify/check.py"],
                   cwd=ROOT, check=True)
    print("Lean reproduced all 211 listed reports and checked the ten refutations.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static", action="store_true", help="Check metadata only, without executing Lean")
    opts = parser.parse_args()
    check_metadata()
    if not opts.static:
        replay()
