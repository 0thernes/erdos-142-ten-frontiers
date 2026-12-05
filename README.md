# Erdős #142 — Ten External Frontiers (Zero-Mathlib Lean 4.35.0)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20(zero%20Mathlib)-brightgreen.svg)](lean-toolchain)

A self-contained, **zero-Mathlib Lean 4.35.0** formalization of **222 kernel-checked theorems** (with **13 flagship declarations** exposed on an isolated, zero-import, 244-line `PalomarChallenge.lean` / `PalomarSolution.lean` contract) attacking **ten active external frontiers** surrounding Erdős Problem #142 (progression-free sets and Roth numbers).

> **Scope & Honesty Boundary:** This repository formalizes landmark 2026 and classical theorems across ten surrounding research frontiers of Erdős Problem #142. It does **not** solve the open asymptotic formula conjecture of Erdős Problem #142 itself. All 222 theorems audit strictly within Lean's three standard axioms `[propext, Classical.choice, Quot.sound]` (with 6 of the 13 Palomar challenge declarations strictly constructive in `[propext, Quot.sound]`, zero `Classical.choice`), **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **zero custom axioms**.

## The 10 External Frontiers Covered

| Area | Frontier & Primary Source | Module | Flagship `TenFrontiers.Palomar` Theorem(s) | Axioms |
|---:|---|---|---|---|
| **1** | **Fourier-Free Density Increment & Varnavides Counting** — Lewko (`arXiv:2605.19310v1`, May 2026) & Varnavides (1959) | `TenFrontiers/FourierFreeDensityIncrement.lean` | `fourier_free_l2_density_increment`, `varnavides_density_3_5_quadratic` | `[propext, Quot.sound]` |
| **2** | **Behrend Tower & Block Induction** — Elsholtz & Roth (`arXiv:2611.40206v1`, Nov 30, 2026) | `TenFrontiers/ElsholtzRothTower.lean` | `elsholtz_roth_thm_3_5_block_induction`, `elsholtz_roth_T3_beats_EHPS_and_555tery` (exact `10,522 / 64,000` beating EHPS 2024 & 555tery 2026) | `[propext, Classical.choice, Quot.sound]` |
| **3** | **Slice Rank Obstruction (`k = 4`) & General `ℓ_{2m}`-Spheres** — Karingula & Lovett (`arXiv:2609.27044v1`, Sep 2026), Behrend (1946), Rankin (1961) | `TenFrontiers/RankinSphereAndSliceObstruction.lean` | `karingula_lovett_thm_3_k4_maximal_slice_rank` (every field `F` & finite abelian `G`), `l2m_sphere_avoid_2m1_ap` (`∀ d, m ≥ 1`) | `[propext, Classical.choice, Quot.sound]` / `[propext, Quot.sound]` |
| **4** | **Counting `I_k(N)` & Exact Block-12 Container Compression** — Balogh–Liu–Sharifzadeh / Yang (`2611.39808`) container program | `TenFrontiers/CountingContainers.lean` | `exact_block12_container_I3_all_N` (`I_3(N) ≤ 705^(N/12) · 2^(N%12)`, exact `I_3(12) = 705 < 7^4`) | `[propext, Quot.sound]` |
| **5** | **Ternary Cap Sets & Transfer Matrix Spectral Dominance** — ZeHua Lu (`arXiv:2611.30110v1`, Nov 23, 2026) | `TenFrontiers/CapSetLiftingAndTransfer.lean` | `lu_2026_round9_spectral_dominance` (exact integer `2×2` spectral dominance of `P₀, P₁, P₂` & 1000th-power inequality certifying `Λ > 2.22920646813`) | `[propext, Classical.choice, Quot.sound]` |
| **6** | **Non-Abelian Groups & Even-Order Baer Trick** — Luca Sabatini (`arXiv:2611.14464v1`, Nov 10, 2026) | `TenFrontiers/SabatiniBaerTransfer.lean` | `sabatini_lemma_2_1_subgroup_density`, `sabatini_class2_baer_abelian_transfer` (abelian `(H² Z(H), ⊕)` preserving `k`-AP-freeness for every `k`) | `[propext, Quot.sound]` (0 `Classical.choice`!) |
| **7** | **Exact Kernel-Checked `r_3(N)` Beyond `N = 49`** — Reflection Half-Split SWAR Engine | `TenFrontiers/ExactR3Extension.lean` | `exact_r3_50_51_and_plateau` (`r_3(50) = 16`, `r_3(51) = 17`, and entire plateau `r_3(41..50) = 16`) | `[propext, Classical.choice, Quot.sound]` |
| **8** | **Modular 3-AP Saturation in `ℤ_m`** — Bence Csajbók & Zoltán Lóránt Nagy (`arXiv:2606.30186v1`, Jun 29, 2026) | `TenFrontiers/CsajbokNagySaturation.lean` | `csajbok_nagy_thm_1_2_all_m` (`∀ m ≥ 1, ∃ A, Complete3APFreeZm m A ∧ |A|² < 4m`) | `[propext, Classical.choice, Quot.sound]` |
| **9** | **Biased `(1:q)` Maker–Breaker `k`-AP Games** — Erdős–Selfridge (1973) & Beck (1982) | `TenFrontiers/BiasedMakerBreakerKAP.lean` | `biased_kap_maker_first_breaker_wins` (`N(N-1) < 2(k-1)(q+1)^(k-1)` guarantees Breaker wins Maker-first) | `[propext, Classical.choice, Quot.sound]` |
| **10** | **Palomar Registry Standard Contract & 6-Kernel Replay** | `PalomarChallenge.lean`, `PalomarSolution.lean`, `comparator.json`, `formalization.yaml` | Standalone zero-import 244-line challenge, `NonVacuity.lean` (9 witnesses), `Falsify/` (10 negative tests), and official `PalomarSubmission` CI | Strictly verified |

## Reproduce Locally (Lean 4.35.0, Zero Dependencies)

```bash
# 1. Build all 9 proof modules, PalomarSolution, NonVacuity, and PalomarChallenge
lake build
lake build PalomarChallenge

# 2. Verify PalomarChallenge.lean compiles with ZERO candidate-local imports
LEAN_PATH="" lean PalomarChallenge.lean

# 3. Audit axioms across all 222 theorems (must match AXIOMS.txt byte-for-byte)
lake env lean VerifyAxioms.lean > ci_axioms.txt
diff -u --strip-trailing-cr AXIOMS.txt ci_axioms.txt

# 4. Run independent external kernel verification & Palomar comparator
lake env leanchecker --fresh PalomarSolution
lake env leanchecker --fresh TenFrontiers
lake env leanchecker --fresh NonVacuity
lake check --paranoid
lake comparator --config comparator.json --paranoid

# 5. Verify all 10 negative falsification tests fail elaboration
for f in Falsify/*.lean; do
  ! lake env lean "$f"
done
```

## Author & License

- **Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648), GitHub `@0thernes`)
- **License:** [Apache-2.0](LICENSE)
- **Companion Atlas:** [`0thernes/erdos-142-atlas`](https://github.com/0thernes/erdos-142-atlas)
