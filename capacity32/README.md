# A 32-step lower-bound candidate for the ternary cap-set constant

**Proposed bound** $\Lambda > 2.22965686417$, using the seven-dimensional alphabets and grouped filling of [ZeHua Lu](https://arxiv.org/abs/2611.30110v1), especially Lemma 5.1, Table 2 and Proposition 5.2. The finite checks are reproducible. Mathematical review of the external inputs and priority is open. Erdős #142 concerns integers and remains open.

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Walk proof](Synchronization.lean) · [Spectral proof](Spectral.lean)

## Why the rule works

Keep [Jack Linge’s 27 rows](https://github.com/Jacklinge12/capset-capacity-bound/tree/9e6632aea4ba76622e99885651350e9079aebe4c/certs), including blocker 236. Close a walk in 32 steps, delete the scalar at step 0 and embed at step 16. A blocker anywhere admits the walk. Otherwise allow at most 21 zero source ports and require a score of at least 33. The six live row types in lexicographic order score 1, 2, 3, 0, 1, 0, except at step zero where they score 1, 3, 5, 0, 2, 0.

* In state 1, a conflicting triple would require 64 zero ports. Three accepted walks allow at most 63.
* In state 2, a conflicting triple can score at most 98 in total. Three accepted walks require at least 99.

The second score uses an inequality on compatible triples. This leaves slack on type BFF. The paper defines the types and explains why these two cases exhaust the obstructions.

## Reproduce from the repository root

Use Python 3.10 or newer, standard library only, and the repository's pinned Lean 4.36.0 toolchain.

```sh
python -B capacity32/verify.py
python -B capacity32/verify_walk.py
python -B capacity32/test_walk.py
lake build TenFrontiers.CapSetLiftingAndTransfer
lake env lean capacity32/Synchronization.lean
lake env lean capacity32/Spectral.lean
```

To rebuild the manuscript, run `tectonic capacity32/paper.tex`. Both checkers start at 2 using the nine-point cap in dimension 3. They check each of the following as a strict target and use it as the next seed.

| Round | Target | Main determinant margin | First tail | Second tail |
|---:|---:|---:|---:|---:|
| 1 | 2.229315 | 242642745822244 | 62316995278148814 | 5458975367652053 |
| 2 | 2.22965637 | 5096966378188 | 62563537830041549 | 5692966714110758 |
| 3 | 2.2296568634 | 36132692313 | 62568315989894051 | 5697995574095943 |
| 4 | 2.22965686416 | 4753836760 | 62568345454841182 | 5698026769647384 |
| 5 | 2.22965686417 | 175908281 | 62568349746471275 | 5698031321488886 |

The margins are the absolute signed-test determinants after checking their signs, divided by the squared grid scale, multiplied by $10^{18}$ and rounded down. The independent verifier reports eigenvalue margins, so its integers differ. Neither method uses floating point.

## Evidence and credit

- `Synchronization.lean` checks all 19,683 ordered triples and proves the walk theorem with aggregate port matching. The theorem uses only Lean's standard axioms.
- `verify.py` checks the seed, all price witnesses and the normalized dynamic program with directed rounding. It matches the 15 enclosures in `Spectral.lean`, which proves positive-vector bounds for all powers via the project's earlier Perron lemmas.
- `verify_walk.py` uses a separate integer dynamic program, rounding the slot prices once and testing spectral radii by integer square roots. `test_walk.py` includes exhaustive short-walk comparison and negative controls.
- The implication from the computational checks to the growth rate is a mathematical argument in the paper. The Lean files do not formalize the dynamic program, the grouped-node construction, the filling argument or the asymptotic theorem.
- The project builds on Lu, [Alexander LaVerdi](https://github.com/alexanderlvdi/capset-lower-bound-/tree/aa3817c) and [Linge](https://github.com/teorth/optimizationproblems/pull/525). The gain over Linge’s listed decimal is 0.00000725827. The new calculation does not assume any of their announced decimal bounds. This is a collaborative, AI-assisted project directed by Alexander Stephen Donahue. Independent external review is pending.

## Replay of Lu’s Appendix C

Lu’s own supplementary program was run with Python 3.14 using `python -I -B verify_appendix_c.py` beside its three tables from `anc/appendix_c_data.zip` in the [arXiv source](https://arxiv.org/src/2611.30110v1). This is a reproduction of the author’s numerical calculation. It shares the assumptions and implementation of the original and leaves the mathematical proof of the grouped-node lemma to review.

The following SHA-256 digests identify the extracted files.

```text
fa7ca97e5d403a63beb929fe115b8c871d737b6ae850927c381d17d7e38d463d  verify_appendix_c.py
992d2411f04680aa866428c5f8817b3d23f82b048e1414ce0676acc713ba27f2  matching.tsv
72e2339aad7f04ec715a93d5dabff904c2438091a51cf76869370045af66addd  reader_rows.tsv
05ff1a61695db6dd8adfc7d6a0037ae17a02673905de0e456869c69b4045f4a6  node_rates.tsv
```

The run printed the following rates and returned success.

```text
Enumerated 26103 profiles. Nonzero failure classes: 671 611 645
144 313436531305 328092514121 exact fractions agree
182 313436531305 328035264355 exact fractions agree
183 313436531305 328032524173 exact fractions agree
252 313436531305 327984670844 exact fractions agree
641 313436531305 327904358794 exact fractions agree
```
