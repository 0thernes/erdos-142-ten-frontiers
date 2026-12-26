# Erdős #142 · Six Lean results from four additive combinatorics preprints

[![GitHub CI](https://github.com/0thernes/erdos-142-ten-frontiers/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/0thernes/erdos-142-ten-frontiers/actions/workflows/ci.yml) · [Lean 4.36.0](lean-toolchain) · [Apache 2.0](LICENSE) · [Citation](CITATION.cff) · [Release v1.1.1](https://github.com/0thernes/erdos-142-ten-frontiers/releases/tag/v1.1.1)

These files use Lean without Mathlib. They cover density and transfer in groups, small maximal progression-free sets, slice rank and a discrete block construction. **Erdős #142 remains open.** The project is self-assessed. The [scope and source correspondence](formalization.yaml) identify the mathematical restrictions and authors of the original preprints.

## How to check a claim

| Evidence | Coverage | Boundary |
|---|---|---|
| [Challenge](PalomarChallenge.lean) · [Solution](PalomarSolution.lean) · [Comparator](comparator.json) | Six named statements. The challenge has six intentional `by sorry` placeholders and no imports. The solution supplies their proofs. | The comparison covers the formal statements below. A reader still needs to compare them with the cited paper versions. |
| [Dependency queries](VerifyAxioms.lean) · [Expected output](AXIOMS.txt) | 211 distinct named declarations, including the six compared statements. | These are the listed declarations. The file does not inventory every private lemma. |
| [Ten refutations](Falsify/) · [Checker](Falsify/check.py) | Ten Lean proofs of the negations of the original false propositions. [The audit](audit.py) runs the checker for each named proof and its dependencies. | These proofs are separate from the 211 reports. A compiler error by itself supplies no mathematical evidence. |
| [27-step manuscript](capacity27_record/paper.pdf) · [32-step manuscript](capacity32/paper.pdf) | Two cap-set studies with their own Lean and Python checks. | The analytic transfers to growth constants require separate review. Neither study is compared by Palomar. |

The release link identifies a fixed edition. For the subsequent verification and manuscript revisions on `main`, cite the exact output of `git rev-parse HEAD` with the repository URL. The published tag is unchanged.

## Which rank bound applies?

For $A$ in an abelian group write $D=\{2a:a\in A\}$. An equal-endpoint solution $x=z\ne y$ is possible when $2x=2y$. Thus one cannot freely carry an estimate from odd-order groups to groups with two-torsion. The [doubling-fibre theorem and Lean replay](https://github.com/0thernes/erdos-142-bose-fermi-tensor-frontiers/tree/297d5d3078dbef401d1d7b2925614596373598e4/errata/doubling/proof) count those ordered triples in $T$ and the solutions with distinct endpoints in $M$. For the indicator tensor of $x+z=2y$ over any field they give

$$
|A|^2\le (|A|+T+M)\operatorname{sr}(X),\qquad \operatorname{sr}(X)\le |D|.
$$

Test the omission of $T$ on the whole group $A=({\mathbb Z}/2)^d$ for $d\ge1$. Every solution has $x=z$, every midpoint is allowed, and $X$ is a single nonzero slice. Dropping $T$ would give $|A|^2\le |A|$. The linked proof uses Mathlib in a separate project.

The [cap-set comparison](https://github.com/0thernes/erdos-142-atlas/tree/d2273bd8be398c83bd2c1a999a2567f35330b38a/lab/capset_packing) concerns powers of the ternary field, where doubling is injective. Its finite matrix calculation and two recursive packing hypotheses are separate from the formal results in this repository.

## Six compared statements

The namespace is `TenFrontiers.Palomar`. The first two proofs avoid `Classical.choice`. The table records the dependencies of each compared solution.

| # | Theorem (`TenFrontiers.Palomar.*`) | Primary 2026 Source & Exact Scope | Axioms |
|---:|---|---|---|
| **1** | `sabatini_lemma_2_1_subgroup_density` | Luca Sabatini ([arXiv:2611.14464v1](https://arxiv.org/abs/2611.14464v1), Lemma 2.1): finite-group `k`-progression subgroup/subset density monotonicity `\|A\| · \|H\| ≤ r_H · \|G\|` | `[propext, Quot.sound]` |
| **2** | `sabatini_class2_baer_abelian_transfer` | Luca Sabatini ([arXiv:2611.14464v1](https://arxiv.org/abs/2611.14464v1), Lemmas 3.2–3.3): generalized even-order Baer trick constructing an abelian group on the subgroup `H² Z(H)` (explicitly proved closed under `1`, `·`, `⁻¹` in `H`) whose `k`-progression-free subsets coincide with those of `H` for every `k` | `[propext, Quot.sound]` |
| **3** | `csajbok_nagy_thm_1_2_all_m` | Bence Csajbók & Zoltán Lóránt Nagy ([arXiv:2606.30186v1](https://arxiv.org/abs/2606.30186v1), Theorem 1.2): for every integer `m ≥ 1`, there exists a complete (inclusion-maximal) 3-AP-free subset `A ⊆ ℤ/mℤ` with `\|A\|² < 4m` | `[propext, Classical.choice, Quot.sound]` |
| **4** | `karingula_lovett_thm_3_k4_maximal_slice_rank` | Sankeerth Rao Karingula & Shachar Lovett ([arXiv:2609.27044v1](https://arxiv.org/abs/2609.27044v1), Theorem 3, `k = 4`): over every field `F` and finite abelian group `G`, every faithful 4-AP tensor `S : G⁴ → F` has exact slice rank `sr(S) = \|G\|` (both `≤ \|G\|` and `≥ \|G\|`) | `[propext, Classical.choice, Quot.sound]` |
| **5** | `elsholtz_roth_thm_3_5_block_induction` | Christian Elsholtz & Arnd Roth ([arXiv:2611.40206v1](https://arxiv.org/abs/2611.40206v1), Theorem 3.5): discrete resolution-`4Q` arbitrary-dimension block induction `B ↦ B⁺(F, β)` for `Q ≥ 1`, `β ≤ Q` | `[propext, Classical.choice, Quot.sound]` |
| **6** | `elsholtz_roth_T3_beats_EHPS_and_555tery` | Christian Elsholtz & Arnd Roth ([arXiv:2611.40206v1](https://arxiv.org/abs/2611.40206v1), Lemma 4.2 & Prop. 4.5): discrete 3D block `T₃(1/8, 2/5)` on `(ℤ/40ℤ)³` — non-midpoint reducibility, exact `inT3Bool ↔ T3Block` bridge, exact grid count `10,522 / 64,000`, and strict per-dimension integer density comparisons beating `(7/24)³` and `(73/250)³` | `[propext, Classical.choice, Quot.sound]` |

## Six companion topics

These results are outside the six-statement comparison. See the [library imports](TenFrontiers.lean) and [concrete instances](NonVacuity.lean).

- [Exact Roth numbers](TenFrontiers/ExactR3Extension.lean) — `exact_r3_plateau_41_50` proves $r_3(N)=16$ for every integer $41 ≤ N ≤ 50$. The proof combines a 16-point witness on 41 sites with the upper bound on 50 sites. At 51 sites, `exact_r3_51` combines a one-step upper bound with a 17-point witness. The [axiom report](AXIOMS.txt) lists both results and `exact_r3_50`.
- `TenFrontiers/FourierFreeDensityIncrement.lean` — exact integer `L²` variance identity and pigeonhole increment (motivated by Mark Lewko `arXiv:2605.19310v1`) plus a fixed-density `3/5` Varnavides counting bound.
- `TenFrontiers/RankinSphereAndSliceObstruction.lean` (Part II) — Behrend/Rankin integer `ℓ_{2m}`-sphere `(2m + 1)`-AP-freeness in `ℤ^d`.
- `TenFrontiers/CountingContainers.lean` — submultiplicativity and exact block-12 upper bound `I_3(N) ≤ 705^⌊N/12⌋ · 2^(N mod 12)` (`I_3(12) = 705 < 7^4`).
- `TenFrontiers/CapSetLiftingAndTransfer.lean` — cap-set product lifting in `𝔽₃^n` and exact integer verification of ZeHua Lu's (`arXiv:2611.30110v1`, App. A.4) Round-9 `2×2` transfer matrices `P₀, P₁, P₂` and 1000th-power inequality.
- `TenFrontiers/BiasedMakerBreakerKAP.lean` — Beck (1982) biased `(1:q)` potential theorem (generalizing Erdős–Selfridge 1973) instantiated on `k`-APs under exact disjoint board-partition rules.

## Reproduce the checks

Use the pinned Lean toolchain and Python 3.10 or later. Run from a clean checkout. The first block is portable, including on Windows with `python` in place of `python3`.

~~~sh
git rev-parse HEAD
lake build
lake build PalomarChallenge
python3 -I -B audit.py
python3 -I -B check_capacity.py
~~~

The first script checks versions, the statement list, the 27-step file manifest, all 211 expected dependency reports and ten additional refutations. The ten files must compile successfully. Older tests that accepted any elaboration failure provide no proof of a negation. To inspect metadata without executing Lean, use `python3 -I -B audit.py --static`. The second script runs both supplements, including the 27 named dependency checks for the 27-step study. A mismatch or a Lean failure exits unsuccessfully.

For sandboxed checks use Linux with bubblewrap, as in the [workflow](.github/workflows/ci.yml). The comparator checks the signatures against the separate challenge module.

~~~sh
LEAN_PATH="" lean PalomarChallenge.lean
lake env leanchecker --fresh PalomarSolution
lake env leanchecker --fresh TenFrontiers
lake env leanchecker --fresh NonVacuity
lake env leanchecker-paranoid --fresh PalomarSolution
lake env leanchecker-paranoid --fresh NonVacuity
lake check --paranoid
lake comparator --config comparator.json --paranoid
~~~

## Cap-set studies

**[Correction to the 27-step paper, Table 2](capacity27_record/README.md).** The revised manuscript aligns twelve rates and six weights with the inputs used by Lean and Python. The three target values and the matrices are unchanged. The replay checks the printed parameters and matrix entries.

| Study | Proposed bound | Evidence and limits |
|---|---|---|
| [27 steps](capacity27_record/README.md) · [TeX](capacity27_record/paper.tex) | $C_4 > 2.2297157343$ | The [proof boundary](capacity27_record/STATEMENT_FIDELITY.md) separates the finite checks from the random-row argument, grouping and limit transfer. Feasibility of the pivot code leaves optimality open. |
| [32 steps](capacity32/README.md) · [TeX](capacity32/paper.tex) | $\Lambda > 2.22965686417$ | The walk exclusion and numerical certificates rely on the alphabet and grouped filling argument in Lu's work for the asymptotic conclusion. |

These values concern ternary cap sets. We make no current priority claim. For the interval problem and further projects see the [research Atlas](https://github.com/0thernes/erdos-142-atlas) and [Frontier Dossier](https://github.com/0thernes/erdos-142-frontier-dossier).

## Related research at fixed revisions

The following independent projects have their own toolchains and proof boundaries. The links identify the cited snapshots.

**Which finite-field question is being asked?** Over the field with three elements, a nonconstant three-term progression fills an affine line. At order 19 a three-term progression uses only three points of a 19-point line. Bounds for avoiding these two configurations have different scopes.

| Question | Reproducible result | Limit |
| --- | --- | --- |
| Avoid a whole line in three dimensions at order 19 | [At most 6,125 points](https://github.com/0thernes/erdos-142-atlas/blob/21f22b1c764a89bd4ce1d6d0611f06d8a8612543/lab/ag3q_farkas_records/Order19.lean) in Lean 4.35.0. The [Dossier tool](https://github.com/0thernes/erdos-142-frontier-dossier/blob/c52cf86d0a4111ec85ed9ca5b0c5f715d764563e/docs/AFFINE_734.md) checks proposed complements. | [Three certificate formats](https://github.com/0thernes/erdos-142-atlas/tree/b73c282d1c22dd955e2048ac2823c547130e0258/lab/ag3q_barrier) cannot exclude size 734. Equality remains open in that study. |
| Bound a size sequence from hyperplane slices | [Shifted induction](https://github.com/0thernes/erdos-142-battlespace-campaign-v60/blob/ffc2f1f2b9b1b463379825933657d25e1b785327/CampaignV60/ShiftedBound.lean) gives $(n+2)R(n)\le 2p^n$ for the stated recurrence and size bounds, including $R(0)\le 1$. | The [pair and triple count conversion](https://github.com/0thernes/erdos-142-battlespace-campaign-v60/blob/ffc2f1f2b9b1b463379825933657d25e1b785327/CampaignV60/RawMoments.lean) uses actual counts as hypotheses. The general prime-field geometry remains a paper proof. |

These external results are outside the six-statement comparison and the two cap-set studies in this repository.

- [Five-term digits](https://github.com/0thernes/erdos-142-atlas/blob/b7375ff55e1e599b00a9f7680792624cada0d063/lab/five_fronts/digits/README.md) and [concentration](https://github.com/0thernes/erdos-142-atlas/blob/b7375ff55e1e599b00a9f7680792624cada0d063/lab/five_fronts/concentration/README.md). [Replay the four Lean projects](https://github.com/0thernes/erdos-142-atlas/blob/b7375ff55e1e599b00a9f7680792624cada0d063/lab/five_fronts/VERIFICATION.md). The concentration bound uses the two-interval construction. Combining it with the three-interval alphabet remains [open](https://github.com/0thernes/erdos-142-atlas/issues/20).
- [Counting triples](https://github.com/0thernes/erdos-142-atlas/blob/dc65a1aaaaeb8105b923a29b7489934caec99643/lab/entropy_sharp/README.md) and [finite-field line blockers](https://github.com/0thernes/erdos-142-atlas/tree/83e6d51ff27a1274e4f220bc5ea8ec02c23dd974/lab/h5_five). [H5 v1.1.1](https://github.com/0thernes/erdos-142-atlas/releases/tag/h5-encoding-v1.1.1) separates the Lean proof of the five placements from the computer-assisted upper bound of 70. [Open formalization steps](https://github.com/0thernes/erdos-142-atlas/issues/15).
- [Two-band alphabet](https://github.com/0thernes/erdos-142-frontier-dossier/tree/bb069e343546966b4c772b2c654bf7449b5f78f8/lab/prefix_barrier) and [uniform five-term construction](https://github.com/0thernes/erdos-142-frontier-dossier/tree/bb069e343546966b4c772b2c654bf7449b5f78f8/lab/five_uniform).

**One set for every prefix · SP-46 · 20 December 2026.** The [Atlas proof](https://github.com/0thernes/erdos-142-atlas/blob/55c7981d9144c6d05a0a051f758d0a3d0f1f859c/lab/strict_quarter/StrictQuarter.lean) gives one infinite set of nonnegative integers with no nonconstant three-term arithmetic progression. At every positive length $n$ it contains at least $(1/4+1/(4q))r_3(n)$ points in $[0,n)$ for the same positive integer $q$, where $r_3(n)$ is the finite maximum. The [paper](https://github.com/0thernes/erdos-142-atlas/blob/55c7981d9144c6d05a0a051f758d0a3d0f1f859c/lab/strict_quarter/StrictQuarter.pdf) and [replay instructions](https://github.com/0thernes/erdos-142-atlas/blob/55c7981d9144c6d05a0a051f758d0a3d0f1f859c/lab/strict_quarter/README.md) use a separate Lean 4.35.0 project. The six comparator statements here are unchanged.

**Related Atlas study · 20 December 2026.** The separate [Lean 4.35.0 and Mathlib study](https://github.com/0thernes/erdos-142-atlas/blob/ab6e91463edb9030c44435e3780ad1ee93f5de01/lab/entropy_sharp/README.md) extends the product bound to unmatched triples at maximum point degree two. It uses a maximum matching favoring pairs with two shared points. The [sharp deletion estimate](https://github.com/0thernes/erdos-142-atlas/blob/ab6e91463edb9030c44435e3780ad1ee93f5de01/lab/entropy_sharp/Credit.lean) additionally requires a charge sum of at most $4b$ for $b$ pairs. The eight-point equality example exceeds this threshold. [The general formal proof remains open](https://github.com/0thernes/erdos-142-atlas/issues/19).

The [related Atlas experiments](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/capset_world_record) have their own assumptions and checks.

## Authorship

Alexander Stephen Donahue · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [Author and automation disclosures](formalization.yaml). The manuscripts contain their own source acknowledgments.


## Other research repositories

Each project has its own assumptions and verification instructions. The six declarations above do not certify these results.

- [131/131 Audited Zero-Mathlib Lean 4.36.0 Suite (`0TH-2026-066`)](https://github.com/0thernes/erdos-142-iter136-audited-lean4) (`v1.0.0`, `6f477499`, `123,453` lines, `4,885` public theorems, `13` formal Lean refutations of raw browser defects; raw extracts preserved at `3/131`)
- [M03 v6 Fixed-Field Working Paper & Companion Checks](https://github.com/0thernes/erdos-142-m03-shared-shift-draft) (`v1.0.1`, `9fe1ddea`, 24-page fixed-$\mathbb{F}_p^n$ draft + `Merge.lean` & `Tags.lean`; unrefereed, Erdős #142 remains open)
- [76-Repo Erdős #142 Observatory & ISR-IPB v56.0 Audited Atlas](https://0thernes.github.io/erdos142-battlespace-dashboard/atlas-v56.html) ([Observatory](https://0thernes.github.io/erdos142-battlespace-dashboard/))
- [Signed asymmetric Behrend construction](https://github.com/0thernes/erdos-142-behrend-4c-signed-asymmetric)
- [Cyclotomic spectral cascade](https://github.com/0thernes/erdos-142-cyclotomic-spectral-cascade) · [Archived version](https://doi.org/10.5281/zenodo.25276688)
- [Bose–Fermi tensor frontiers](https://github.com/0thernes/erdos-142-bose-fermi-tensor-frontiers) · [Archived version](https://doi.org/10.5281/zenodo.25295448)
- [Vandermonde, cyclotomic and ATG barriers](https://github.com/0thernes/erdos-142-vandermonde-cyclotomic-and-atg-barriers)

## Coverage of SHA256SUMS

With a clean Git checkout, run `python3 inventory.py` to compare every staged path except the manifest with its recorded SHA-256. It also rejects unstaged tracked changes. Generated and untracked files are outside this inventory. The hashes describe the Git blobs before checkout conversion. On an unmodified LF checkout, `sha256sum -c SHA256SUMS` checks the listed files directly. Verify the source revision independently. Neither check runs Lean.

For maintainers, stage the intended files first. Run `python3 inventory.py --write`, review and stage SHA256SUMS, then repeat the check. Earlier tags retain their original file sets.
