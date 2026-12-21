# Limitations and Proof Boundaries

1. **Erdős #142 remains open.** Nothing in this repository proves an asymptotic formula for $r_k(N)$ for any fixed $k \ge 3$.
2. **Formalization vs. novelty.** The six Palomar-compared theorems formalize specific results from four 2026 preprints (Sabatini, Csajbók–Nagy, Karingula–Lovett, Elsholtz–Roth), with full primary attribution in `formalization.yaml`. No priority claim is made for those theorems.
3. **Statement fidelity obligation.** `lake comparator --paranoid` certifies that `PalomarSolution.lean` discharges the exact Lean types declared in `PalomarChallenge.lean`, not that the Lean types capture every nuance of the prose preprints without human reading. Consult `formalization.yaml` for exact scope notes.
4. **Cap-set supplements (`capacity27_record`, `capacity32`).** These packages verify finite matrix/walk inequalities and 27 dependency reports; the analytic transfers from finite pivot parameters to asymptotic growth constants remain written arguments requiring independent review.
5. **Peer review.** This repository is self-assessed and has not undergone journal peer review. Green GitHub CI establishes mechanical replay of the declared checks, not mathematical priority or peer review.
