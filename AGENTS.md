# AGENTS.md — erdos-142-ten-frontiers

Canonical agent instructions for `0thernes/erdos-142-ten-frontiers` (Build Standard v1.2.0).

## Scope & Hard Rules

1. **Erdős #142 remains OPEN worldwide.** This repository formalizes six named statements from four 2026 additive combinatorics preprints plus companion zero-Mathlib Lean 4.36.0 libraries and two finite cap-set certificate studies. It does not solve Erdős #142.
2. **Verification gates:** Every edit must preserve zero-Mathlib compilation under `lean-toolchain` (`leanprover/lean4:v4.36.0`), zero forbidden tokens (`sorry`, `admit`, `native_decide`, custom `axiom`, `unsafe`, `partial`) outside `PalomarChallenge.lean`, exact `AXIOMS.txt` parity (211 declarations), all 10 `Falsify/` negation proofs, and `SHA256SUMS` parity via `python3 inventory.py`.
3. **Commit discipline (Build Standard R1–R3):** Commit and push verified changes straight to `main`; keep CI informational. After staging changes, run `python3 inventory.py --write`, stage `SHA256SUMS`, and verify `python3 inventory.py` passes before committing.
4. **Attribution hygiene:** Author is `Alexander Stephen Donahue` (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`). Never assert `"0thernes LLC"`.
5. **See also:** [CLAIMS.md](CLAIMS.md), [LIMITATIONS.md](LIMITATIONS.md), [REPLICATION.md](REPLICATION.md), [formalization.yaml](formalization.yaml), and [repo.yaml](repo.yaml).
