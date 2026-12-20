# Statement Fidelity and Verification Boundary — `capacity27_record`

## What Is Machine-Checked in the Lean 4.36.0 Kernel

The [axiom report](AXIOMS.txt) lists 27 selected declarations from five standalone Lean 4.36.0 modules. Their reported dependencies lie in `[propext, Classical.choice, Quot.sound]`. The table describes the scope of those declarations.

| Module | Kernel-Verified Theorems | Exact Mathematical Content |
|---|---|---|
| `FlagTable2222.lean` | `forward_and_mass_ok`, `reverse_ok`, `cycles_ok`, `eta_exact_identity` | All 625 profiles, 477 edges, source rank $\le 4$, forward/reverse degree $\le 2$ same-block, rank $\le 3$ triangle-free and same-block bidirectional, exact mass $361{,}383{,}945{,}728$, $\eta = 21880668589 / 68719476736 > 0.3184056344$. |
| `PivotCodeS20.lean` | `codewords_and_area_ok`, `distance4_ok`, `area_reduced`, `pivot_B_gt_0_322033912` | All 189 codewords of Hamming weight 10 and shift $\le 20$, all $17{,}766$ pairwise symmetric differences $\ge 4$, exact area $584645/524288$, exact rational inequality $B > 322033912/10^9$ at $b = 126$. The extension to larger block lengths uses the paper’s monotonicity argument. No optimality proof for the code is included in the Lean module. |
| `Alphabets7D.lean` | `disjoint_MM_U`, `alphabet_U_ok`, `alphabet_M_ok` | $\lvert U\rvert = 200$, $\lvert M\rvert = 182$, $(-M-M)\cap U = \varnothing$, and all nested 3-colorings of $U$ and $M$ (including balanced rainbow $v_1+v_6$ on $C$). |
| `Sync27.lean` | `rowTable`, `synchronization` | All $27^3 = 19{,}683$ triples across both halves, proving every compatible accepted triple of length-$27$ closed walks (`t₁ = 13, t₂ = 14`) is identical at every step. |
| `BootstrapRecord.lean` | `le_ceilDiv_mul`, `div_mul_le_self`, `perron_2x2_lower_all_powers`, `round{0,1,2}_rates_ok`, `round{0,1,2}_matrix_ok`, `chain_continuity`, `round{0,1,2}_perron`, `record_margin_vs_prior` | All 12 fixed-precision integer `rateTest` inequalities, exact unrounded in-kernel computation of $L_0, L_1, L_2$, exact entrywise dominance $J_r \cdot (10^{1072} t_r^{964}) \le L_r \cdot (10^{12} t_{\text{den}}^{964})$, and all-powers Perron dominance $\exists v > 0,\ \forall k,\ (10^{12}+1)^k v \le J_r^k v$ across all three rounds $2 \to 2.229369141 \to 2.229715237 \to 2.2297157343$. |

## What remains outside Lean

The candidate $C_4>2.2297157343$ requires all the following links. The [paper](paper.pdf) explains how the inputs are used. Each step below is a point for independent scrutiny.

1. **Retention and recursion.** Verify the random pivot formula, the two-sided decoding argument and the absence of mixed lines for this flag table. The finite tests cover selected masks, edges and weights. Deducing the weighted recursion from them needs a packing argument. The product construction gives supermultiplicativity for total weights at fixed $x$.
2. **Rounding.** The Lean round predicates check particular fixed-precision integer evaluations. Compare their rounding direction with the exact rational bounds in [verify.py](verify.py). The general justification for the interpretation of those tests is a separate obligation.
3. **Alphabet packing.** Check the use of Lu's coloring and filling hypotheses for these parameters before inferring $\kappa(U)\ge64+128q$ and $\kappa(M)\ge Np$. The cardinality and coloring predicates alone do not give these capacity inequalities.
4. **Passage to cap sets.** Verify that grouping the accepted walks gives the required cap sets in dimension $964n$ with the claimed growth, including the boundary substitution and the passage from the transfer matrix to $C_4$. The all-powers matrix lemma concerns integer coordinates.

No matching upper certificate for the pivot-code optimization is included. The distance and area tests apply to one witness. A better code would improve that benchmark without invalidating the witness. Nothing here settles the asymptotic question for integer intervals in Erdős #142.
