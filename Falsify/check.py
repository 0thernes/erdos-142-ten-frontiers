# SPDX-License-Identifier: Apache-2.0
"""Replay the ten refutations with the pinned Lean compiler from lake env."""

import json
from pathlib import Path
import subprocess


CASES = (
    "F01_r3_8_le_3_false",
    "F02_t3_cardinality_off_by_one",
    "F03_k4_slice_rank_drop_bound",
    "F04_I3_12_wrong_count",
    "F05_lu_tail_dominates_J_false",
    "F06_sabatini_subgroup_wrong_direction",
    "F07_r3_50_le_15_false",
    "F08_r3_51_le_16_false",
    "F09_csajbok_nagy_zero_excluded",
    "F10_biased_game_tight_threshold_false",
)


def check(path):
    run = subprocess.run(
        ["lean", "--json", str(path)], capture_output=True, encoding="utf-8", timeout=120
    )
    if run.returncode or run.stderr:
        raise SystemExit(f"{path} failed ({run.returncode})\n{run.stdout}{run.stderr}")
    messages = [json.loads(line) for line in run.stdout.splitlines()]
    if len(messages) != 1 or messages[0]["severity"] != "information":
        raise SystemExit(f"{path}: expected one axiom report\n{run.stdout}")
    report = " ".join(messages[0]["data"].split())
    # Module-local declarations carry the source module in their Lean name.
    theorem = f"'_private.Falsify.{path.stem}.0.refute{path.stem[:3]}'"
    prefix = theorem + " depends on axioms: ["
    if report.startswith(prefix) and report.endswith("]"):
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        if set(report[len(prefix):-1].split(", ")) <= allowed:
            return
    if report != theorem + " does not depend on any axioms":
        raise SystemExit(f"{path}: unexpected axiom report\n{report}")


if __name__ == "__main__":
    expected = [Path("Falsify", name + ".lean") for name in CASES]
    if sorted(Path("Falsify").glob("*.lean")) != expected:
        raise SystemExit("The Falsify file set differs from the ten expected cases.")
    for path in expected:
        check(path)
        print(f"{path}: refutation checked", flush=True)
