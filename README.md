# Erdős #142 — Four 2026 Additive Combinatorics Frontier Formalizations (Zero-Mathlib Lean 4.36.0)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20(zero%20Mathlib)-brightgreen.svg)](lean-toolchain)

A self-contained, **zero-Mathlib Lean 4.36.0** formalization of **six theorems from four 2026 preprints** on progression-free sets exposed on an isolated, zero-import `PalomarChallenge.lean` / `PalomarSolution.lean` contract, accompanied by six verified companion modules in `TenFrontiers/`.

**One set for every prefix · SP-46 · 20 December 2026.** The [Atlas proof](https://github.com/0thernes/erdos-142-atlas/blob/55c7981d9144c6d05a0a051f758d0a3d0f1f859c/lab/strict_quarter/StrictQuarter.lean) gives one infinite set of nonnegative integers with no nonconstant three-term arithmetic progression. At every positive length $n$ it contains at least $(1/4+1/(4q))r_3(n)$ points in $[0,n)$ for the same positive integer $q$, where $r_3(n)$ is the finite maximum. The [paper](https://github.com/0thernes/erdos-142-atlas/blob/55c7981d9144c6d05a0a051f758d0a3d0f1f859c/lab/strict_quarter/StrictQuarter.pdf) and [replay instructions](https://github.com/0thernes/erdos-142-atlas/blob/55c7981d9144c6d05a0a051f758d0a3d0f1f859c/lab/strict_quarter/README.md) use a separate Lean 4.35.0 project. The six comparator statements here are unchanged.

**Related Atlas study · 17 December 2026.** The [five-term digit proofs](https://github.com/0thernes/erdos-142-atlas/blob/9351da89595b13fb3c25e382adaa3904d17d7ccf/lab/five_fronts/digits/README.md) use the Lean 4.35.0 standard library. The [concentration proof](https://github.com/0thernes/erdos-142-atlas/blob/9351da89595b13fb3c25e382adaa3904d17d7ccf/lab/five_fronts/concentration/README.md) uses Mathlib to obtain the logarithmic power $-1/3$. These results have their own replay instructions and do not change the six Lean 4.36.0 theorems in this repository.

**Related Atlas study · 20 December 2026.** The separate [Lean 4.35.0 and Mathlib study](https://github.com/0thernes/erdos-142-atlas/blob/ab6e91463edb9030c44435e3780ad1ee93f5de01/lab/entropy_sharp/README.md) extends the product bound to unmatched triples at maximum point degree two. It uses a maximum matching favoring pairs with two shared points. The [sharp deletion estimate](https://github.com/0thernes/erdos-142-atlas/blob/ab6e91463edb9030c44435e3780ad1ee93f5de01/lab/entropy_sharp/Credit.lean) additionally requires a charge sum of at most $4b$ for $b$ pairs. The eight-point equality example exceeds this threshold. [The general formal proof remains open](https://github.com/0thernes/erdos-142-atlas/issues/19).

**Related Atlas study · 17 December 2026.** The [triple-counting study](https://github.com/0thernes/erdos-142-atlas/blob/dc65a1aaaaeb8105b923a29b7489934caec99643/lab/entropy_sharp/README.md) uses Lean 4.35.0 and Mathlib in a separate project. It proves the paired case in Lean and gives a paper argument for the sharp deletion factor. The four formalizations in this repository keep their own toolchain and assumptions.

> **Scope & Honesty Boundary:** This repository formalizes the six stated 2026 additive combinatorics theorems (plus companion modules outside `comparator.json`). It does **not** claim a solution to the open asymptotic conjecture of Erdős Problem #142. As required by the Palomar Comparator interface, `PalomarChallenge.lean` states the six theorem signatures using **six deliberate `by sorry` proof placeholders** (with zero `sorry` in definitions). All **six compared Solution proofs in `PalomarSolution.lean`** discharge those statements with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **zero custom axioms**, auditing strictly within Lean's standard axioms `[propext, Classical.choice, Quot.sound]` (with both Sabatini Solution proofs strictly constructive in `[propext, Quot.sound]`, zero `Classical.choice`).

**Related finite-field study · 17 December 2026.** The [Atlas study](https://github.com/0thernes/erdos-142-atlas/releases/tag/h5-encoding-v1.0.0) uses Lean 4.35.0 to classify five affine placements and verify the abstract Boolean encoding for the line-blocker search in AG(3,5). The upper bound of 70 remains computer-assisted. This separate [proof and replay](https://github.com/0thernes/erdos-142-atlas/tree/cf8e012ae79726da1059b0405e4cdc38207c6504/lab/h5_five) leaves the six preprint statements and their toolchain unchanged.

**Five-term follow-up · 17 December 2026.** The [two-band theorem](https://github.com/0thernes/erdos-142-frontier-dossier/tree/bb069e343546966b4c772b2c654bf7449b5f78f8/lab/prefix_barrier) limits the passing alphabet to $3q/5+20$ digits, with sharp limiting density $3/5$. The [five-term construction](https://github.com/0thernes/erdos-142-frontier-dossier/tree/bb069e343546966b4c772b2c654bf7449b5f78f8/lab/five_uniform) gives the exact binary coefficient $6(\log_2(5/3))^{1/3}$ with polynomial factor $(\log_2 N)^{-2/3}$ for $N\ge 2^{4096}$. These external studies use Lean 4.35.0. Only the real-valued step needs Mathlib. The six statements compared in this repository are unchanged. [Papers and checked sources](https://github.com/0thernes/erdos-142-frontier-dossier/releases/tag/five-terms-v1.1.0).

## Ternary cap-set constructions

These studies concern cap sets in powers of the field with three elements. They are separate from the six comparator declarations and from the integer problem.

| Construction | Proposed lower bound | What the proof files establish | What the paper uses |
|---|---|---|---|
| [32 steps](capacity32/README.md) | $Λ > 2.22965686417$ | [Walk exclusion](capacity32/Synchronization.lean) and [spectral inequalities](capacity32/Spectral.lean) | [Lu’s alphabet and grouped filling results](capacity32/paper.pdf) |
| [27 steps](capacity27_record/README.md) | $C_4 > 2.2297157343$ | [Finite certificates, synchronization and matrix growth](capacity27_record/STATEMENT_FIDELITY.md) | [Pivot probabilities, the cap-set construction and the limit argument](capacity27_record/paper.pdf) |

The asymptotic conclusions depend on the paper arguments. Numerical comparisons with particular constructions do not establish priority. The [related Atlas experiments](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/capset_world_record) have their own verification scope.

## The 6 Compared Palomar Challenge Declarations (`PalomarChallenge.lean` / `comparator.json`)

| # | Theorem (`TenFrontiers.Palomar.*`) | Primary 2026 Source & Exact Scope | Axioms |
|---:|---|---|---|
| **1** | `sabatini_lemma_2_1_subgroup_density` | Luca Sabatini ([arXiv:2611.14464v1](https://arxiv.org/abs/2611.14464), Lemma 2.1): finite-group `k`-progression subgroup/subset density monotonicity `\|A\| · \|H\| ≤ r_H · \|G\|` | `[propext, Quot.sound]` |
| **2** | `sabatini_class2_baer_abelian_transfer` | Luca Sabatini ([arXiv:2611.14464v1](https://arxiv.org/abs/2611.14464), Lemmas 3.2–3.3): generalized even-order Baer trick constructing an abelian group on the subgroup `H² Z(H)` (explicitly proved closed under `1`, `·`, `⁻¹` in `H`) whose `k`-progression-free subsets coincide with those of `H` for every `k` | `[propext, Quot.sound]` |
| **3** | `csajbok_nagy_thm_1_2_all_m` | Bence Csajbók & Zoltán Lóránt Nagy ([arXiv:2606.30186v1](https://arxiv.org/abs/2606.30186), Theorem 1.2): for every integer `m ≥ 1`, there exists a complete (inclusion-maximal) 3-AP-free subset `A ⊆ ℤ/mℤ` with `\|A\|² < 4m` | `[propext, Classical.choice, Quot.sound]` |
| **4** | `karingula_lovett_thm_3_k4_maximal_slice_rank` | Sankeerth Rao Karingula & Shachar Lovett ([arXiv:2609.27044v1](https://arxiv.org/abs/2609.27044), Theorem 3, `k = 4`): over every field `F` and finite abelian group `G`, every faithful 4-AP tensor `S : G⁴ → F` has exact slice rank `sr(S) = \|G\|` (both `≤ \|G\|` and `≥ \|G\|`) | `[propext, Classical.choice, Quot.sound]` |
| **5** | `elsholtz_roth_thm_3_5_block_induction` | Christian Elsholtz & Arnd Roth ([arXiv:2611.40206v1](https://arxiv.org/abs/2611.40206), Theorem 3.5): discrete resolution-`4Q` arbitrary-dimension block induction `B ↦ B⁺(F, β)` for `Q ≥ 1`, `β ≤ Q` | `[propext, Classical.choice, Quot.sound]` |
| **6** | `elsholtz_roth_T3_beats_EHPS_and_555tery` | Christian Elsholtz & Arnd Roth ([arXiv:2611.40206v1](https://arxiv.org/abs/2611.40206), Lemma 4.2 & Prop. 4.5): discrete 3D block `T₃(1/8, 2/5)` on `(ℤ/40ℤ)³` — non-midpoint reducibility, exact `inT3Bool ↔ T3Block` bridge, exact grid count `10,522 / 64,000`, and strict per-dimension integer density comparisons beating `(7/24)³` and `(73/250)³` | `[propext, Classical.choice, Quot.sound]` |

## Companion Verified Modules (`TenFrontiers/`, Outside `comparator.json`)

The repository also includes six companion verified modules audited in `VerifyAxioms.lean` and `NonVacuity.lean` (excluded from `comparator.json` to keep the Palomar Challenge strictly focused on the six declarations from four preprints above):
- [Exact Roth numbers](TenFrontiers/ExactR3Extension.lean) — `exact_r3_plateau_41_50` proves $r_3(N)=16$ for every integer $41 ≤ N ≤ 50$. The proof combines a 16-point witness on 41 sites with the upper bound on 50 sites. At 51 sites, `exact_r3_51` combines a one-step upper bound with a 17-point witness. The [axiom report](AXIOMS.txt) lists both results and `exact_r3_50`.
- `TenFrontiers/FourierFreeDensityIncrement.lean` — exact integer `L²` variance identity and pigeonhole increment (motivated by Mark Lewko `arXiv:2605.19310v1`) plus a fixed-density `3/5` Varnavides counting bound.
- `TenFrontiers/RankinSphereAndSliceObstruction.lean` (Part II) — Behrend/Rankin integer `ℓ_{2m}`-sphere `(2m + 1)`-AP-freeness in `ℤ^d`.
- `TenFrontiers/CountingContainers.lean` — submultiplicativity and exact block-12 upper bound `I_3(N) ≤ 705^⌊N/12⌋ · 2^(N mod 12)` (`I_3(12) = 705 < 7^4`).
- `TenFrontiers/CapSetLiftingAndTransfer.lean` — cap-set product lifting in `𝔽₃^n` and exact integer verification of ZeHua Lu's (`arXiv:2611.30110v1`, App. A.4) Round-9 `2×2` transfer matrices `P₀, P₁, P₂` and 1000th-power inequality.
- `TenFrontiers/BiasedMakerBreakerKAP.lean` — Beck (1982) biased `(1:q)` potential theorem (generalizing Erdős–Selfridge 1973) instantiated on `k`-APs under exact disjoint board-partition rules.

## Reproduce Locally (Lean 4.36.0, Zero Dependencies)

```bash
# 1. Build all modules, PalomarSolution, NonVacuity, and PalomarChallenge
lake build
lake build PalomarChallenge

# 2. Verify PalomarChallenge.lean compiles with ZERO candidate-local imports
LEAN_PATH="" lean PalomarChallenge.lean

# 3. Compare the selected declarations with AXIOMS.txt, ignoring CRLF differences
lake env lean VerifyAxioms.lean > ci_axioms.txt
diff -u --strip-trailing-cr AXIOMS.txt ci_axioms.txt

# 4. Run independent external kernel verification & Palomar comparator
lake env leanchecker --fresh PalomarSolution
lake env leanchecker --fresh TenFrontiers
lake env leanchecker --fresh NonVacuity
lake check --paranoid
lake comparator --config comparator.json --paranoid

# 5. Prove the ten negations and audit their axioms
lake env python3 Falsify/check.py
```

Each file in [Falsify](Falsify/) states and proves the negation of a specific
modified claim. The script requires all ten files to compile and checks each
named proof's axiom report against the same three-axiom allowance used above.
Earlier revisions counted any elaboration failure as a successful negative
test. Those runs alone provide no proof of the negations.

## Author & License

- **Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648), GitHub `@0thernes`)
- **License:** [Apache-2.0](LICENSE)
- **Companion Atlas:** [`0thernes/erdos-142-atlas`](https://github.com/0thernes/erdos-142-atlas)

## Other research repositories

Each project has its own assumptions and verification instructions. The six declarations above do not certify these results.

- [Signed asymmetric Behrend construction](https://github.com/0thernes/erdos-142-behrend-4c-signed-asymmetric)
- [Cyclotomic spectral cascade](https://github.com/0thernes/erdos-142-cyclotomic-spectral-cascade) · [Archived version](https://doi.org/10.5281/zenodo.25276688)
- [Bose–Fermi tensor frontiers](https://github.com/0thernes/erdos-142-bose-fermi-tensor-frontiers) · [Archived version](https://doi.org/10.5281/zenodo.25295448)
- [Vandermonde, cyclotomic and ATG barriers](https://github.com/0thernes/erdos-142-vandermonde-cyclotomic-and-atg-barriers)
