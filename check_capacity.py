"""Replay the two cap-set supplements with the repository toolchain."""
from pathlib import Path
import subprocess
import tempfile
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit import ROOT, check_metadata, lean, read, reports, require


def replay27():
    expected = reports(read("capacity27_record/AXIOMS.txt"))
    got = {}
    for p in sorted((ROOT / "capacity27_record").glob("*.lean")):
        names = [n for n in expected if n.startswith(f"Capacity27Record.{p.stem}.")]
        require(names, f"No reports for {p.name}")
        with tempfile.TemporaryDirectory(dir=ROOT) as folder:
            scratch = Path(folder) / p.name
            scratch.write_bytes(p.read_bytes() + ("\n" + "".join(
                f"#print axioms {name}\n" for name in names)).encode("utf8"))
            result = reports(lean(str(scratch.relative_to(ROOT))))
        require(set(result) == set(names), f"Unexpected reports in {p.name}")
        got.update(result)
        print(f"{p.name} passed with {len(names)} reports", flush=True)
    require(got == expected, "Lean dependencies changed for the 27-step study")


def replay32():
    for filename, n in [("Synchronization", 1), ("Spectral", 3)]:
        checks = reports(lean(f"capacity32/{filename}.lean"))
        require(len(checks) == n, f"Check reports for {filename}")
        print(f"{filename} passed with {n} reports", flush=True)


if __name__ == "__main__":
    check_metadata()
    for case in ["capacity27_record/verify.py", "capacity32/verify.py",
                 "capacity32/verify_walk.py", "capacity32/test_walk.py"]:
        subprocess.run([sys.executable, "-E", "-s", "-B", "-X", "utf8", case],
                       cwd=ROOT, check=True)
    replay27()
    replay32()
    print("Finite certificates replayed. Analytic transfers require separate review.")
