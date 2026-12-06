# Erdős #142 — Ten External Frontiers (Zero-Mathlib Lean 4.35.0)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20(zero%20Mathlib)-brightgreen.svg)](lean-toolchain)

A self-contained, **zero-Mathlib Lean 4.35.0** formalization of **219 kernel-checked theorems** across 9 standalone modules, with **10 self-contained theorems on progression-free sets and arithmetic progressions** exposed on an isolated, zero-import `PalomarChallenge.lean` / `PalomarSolution.lean` contract.

> **Scope & Honesty Boundary:** This repository formalizes the stated theorems on progression-free sets across active additive combinatorics frontiers surrounding Erdős Problem #142. It does **not** claim a solution to the open asymptotic formula conjecture of Erdős Problem #142 itself. All 219 audited theorems sit strictly within Lean's three standard axioms `[propext, Classical.choice, Quot.sound]` (with 4 of the 10 Palomar challenge declarations strictly constructive in `[propext, Quot.sound]`, zero `Classical.choice`), **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **zero custom axioms**.

## The 10 Compared Palomar Challenge Declarations (`PalomarChallenge.lean` / `comparator.json`)

| # | Theorem (`TenFrontiers.Palomar.*`) | Primary Source & Exact Scope | Axioms |
|---:|---|---|---|
| **1** | `sabatini_lemma_2_1_subgroup_density` | Luca Sabatini (`arXiv:2611.14464v1`, Lemma 2.1): finite-group `k`-AP subgroup/subset density monotonicity `|A| · |H| ≤ r_H · |G|` | `[propext, Quot.sound]` |
| **2** | `sabatini_class2_baer_abelian_transfer` | Luca Sabatini (`arXiv:2611.14464v1`, Lemmas 3.2–3.3): generalized even-order Baer trick constructing an abelian group on `H² Z(H)` preserving `k`-AP-freeness for every `k` in any class-2 nilpotent group | `[propext, Quot.sound]` |
| **3** | `csajbok_nagy_thm_1_2_all_m` | Bence Csajbók & Zoltán Lóránt Nagy (`arXiv:2606.30186v1`, Theorem 1.2): complete 3-AP-free subset of `ℤ/mℤ` with `|A|² < 4m` for every integer `m ≥ 1` | `[propext, Classical.choice, Quot.sound]` |
| **4** | `karingula_lovett_thm_3_k4_maximal_slice_rank` | Sankeerth Rao Karingula & Shachar Lovett (`arXiv:2609.27044v1`, Theorem 3, `k = 4`): maximal slice rank `≥ |G|` for every faithful 4-AP tensor over every field `F` and finite abelian group `G` | `[propext, Classical.choice, Quot.sound]` |
| **5** | `elsholtz_roth_thm_3_5_block_induction` | Christian Elsholtz & Arnd Roth (`arXiv:2611.40206v1`, Theorem 3.5): discrete resolution-`4Q` arbitrary-dimension block induction `B ↦ B⁺(F, β)` | `[propext, Classical.choice, Quot.sound]` |
| **6** | `elsholtz_roth_T3_beats_EHPS_and_555tery` | Christian Elsholtz & Arnd Roth (`arXiv:2611.40206v1`, Prop. 4.5): non-midpoint reducibility of `T₃(1/8, 2/5)` on `(ℤ/40ℤ)³`, exact `inT3Bool ↔ T3Block` bridge, exact grid count `10,522 / 64,000`, and strict inequalities beating `(7/24)³` and `(73/250)³` | `[propext, Classical.choice, Quot.sound]` |
| **7** | `exact_r3_50_51_and_plateau` | Exact kernel-checked Roth numbers `r_3(50) = 16`, `r_3(51) = 17`, and the complete plateau `r_3(N) = 16` for all `41 ≤ N ≤ 50` (via Reflection Half-Split SWAR engine) | `[propext, Classical.choice, Quot.sound]` |
| **8** | `l2m_sphere_avoid_2m1_ap` | Behrend (1946) / Rankin (1961): every integer `ℓ_{2m}`-sphere in `ℤ^d` avoids non-trivial `(2m + 1)`-term arithmetic progressions for all `d` and `m ≥ 1` | `[propext, Quot.sound]` |
| **9** | `varnavides_density_3_5_quadratic` | P. Varnavides (1959): explicit counting lower bound `4 Q N ≤ 2560 · count3APs(N, A) + 560 Q²` (`Q = ⌊N/300⌋`) for all `N` and `|A| ≥ (3/5) N`, giving `Ω(N²)` non-trivial 3-APs for all `N ≥ 300` | `[propext, Quot.sound]` |
| **10** | `biased_kap_maker_first_breaker_wins` | Erdős–Selfridge (1973) & Beck (1982): biased `(1:q)` Maker–Breaker `k`-AP game under exact disjoint board-partition rules; `N(N-1) < 2(k-1)(q+1)^(k-1)` guarantees Breaker wins Maker-first for all `N, k ≥ 3, q ≥ 1` | `[propext, Classical.choice, Quot.sound]` |

## Companion Verified Modules (`TenFrontiers/`, Outside `comparator.json`)

In addition to the 10 declarations compared on the Palomar Challenge surface, `TenFrontiers/` includes three verified companion modules audited in `VerifyAxioms.lean` and `NonVacuity.lean`:
- `TenFrontiers/FourierFreeDensityIncrement.lean` — exact integer `L²` variance identity and pigeonhole density-increment step (`fourier_free_l2_density_increment`, motivated by Mark Lewko `arXiv:2605.19310v1`).
- `TenFrontiers/CountingContainers.lean` — submultiplicativity and exact block-12 upper bound `I_3(N) ≤ 705^(N/12) · 2^(N%12)` with kernel-verified `I_3(3) = 7`, `I_3(9) = 169`, `I_3(12) = 705 < 7^4`.
- `TenFrontiers/CapSetLiftingAndTransfer.lean` — cap-set product lifting in `𝔽₃^n` (`9`-cap in `𝔽₃³`, `20`-cap in `𝔽₃⁴`) and exact integer verification of ZeHua Lu's (`arXiv:2611.30110v1`, App. A.4) Round-9 `2×2` transfer matrices `P₀, P₁, P₂` and 1000th-power inequality certifying `Λ > 2.22920646813`.

## Reproduce Locally (Lean 4.35.0, Zero Dependencies)

```bash
# 1. Build all 9 proof modules, PalomarSolution, NonVacuity, and PalomarChallenge
lake build
lake build PalomarChallenge

# 2. Verify PalomarChallenge.lean compiles with ZERO candidate-local imports
LEAN_PATH="" lean PalomarChallenge.lean

# 3. Audit axioms across all 219 theorems (must match AXIOMS.txt byte-for-byte)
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
