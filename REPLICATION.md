# Replication Protocol

## Requirements

- **OS:** Linux, macOS, or Windows (Ubuntu 24.04 with `bubblewrap` required for full Palomar paranoid comparator replay).
- **Lean toolchain:** Pinned in [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.36.0`). Zero Mathlib dependency.
- **Python:** 3.10 or later (standard library only).

## Clean-Clone Verification Steps

```bash
git clone https://github.com/0thernes/erdos-142-ten-frontiers.git
cd erdos-142-ten-frontiers
git rev-parse HEAD
python3 inventory.py
lake build
lake build PalomarChallenge
python3 -I -B audit.py
python3 -I -B check_capacity.py
```

## Multi-Kernel & Palomar Paranoid Replay (Linux)

```bash
LEAN_PATH="" lean PalomarChallenge.lean
lake env leanchecker --fresh PalomarSolution
lake env leanchecker --fresh TenFrontiers
lake env leanchecker --fresh NonVacuity
lake env leanchecker-paranoid --fresh PalomarSolution
lake env leanchecker-paranoid --fresh NonVacuity
lake check --paranoid
lake comparator --config comparator.json --paranoid
```

## Expected Results

| Check | Expected outcome |
|---|---|
| `python3 inventory.py` | Exit 0; all tracked paths match `SHA256SUMS` |
| `lake build` | Exit 0 (`Build completed successfully (28 jobs).`) |
| `python3 -I -B audit.py` | Exit 0; 6 comparator statements, 211 axiom reports, 10 refutations pass |
| `python3 -I -B check_capacity.py` | Exit 0; 27-step and 32-step finite certificates pass |
