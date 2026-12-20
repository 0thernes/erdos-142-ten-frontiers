# Statement Fidelity and Verification Boundary — `capacity27_record`

## What Is Machine-Checked in the Lean 4.36.0 Kernel

The [axiom report](AXIOMS.txt) lists 27 selected declarations from five standalone Lean 4.36.0 modules. Their reported dependencies lie in `[propext, Classical.choice, Quot.sound]`. The table describes the scope of those declarations.

| Module | Kernel-Verified Theorems | Exact Mathematical Content |
|---|---|---|
| `FlagTable2222.lean` | `forward_and_mass_ok`, `reverse_ok`, `cycles_ok`, `eta_exact_identity` | All 625 profiles, 477 edges, source rank $\le 4$, forward/reverse degree $\le 2$ same-block, rank $\le 3$ triangle-free and same-block bidirectional, exact mass $361{,}383{,}945{,}728$, $\eta = 21880668589 / 68719476736 > 0.3184056344$. |
| `PivotCodeS20.lean` | `codewords_and_area_ok`, `distance4_ok`, `area_reduced`, `pivot_B_gt_0_322033912` | All 189 codewords of Hamming weight 10 and shift $\le 20$, all $17{,}766$ pairwise symmetric differences $\ge 4$, exact area $584645/524288$, exact rational inequality $B > 322033912/10^9$ at $b = 126$. The extension to larger block lengths uses the paper’s monotonicity argument. No optimality proof for the code is included in the Lean module. |
| `Alphabets7D.lean` | `disjoint_MM_U`, `alphabet_U_ok`, `alphabet_M_ok` | $\lvert U\rvert = 200$, $\lvert M\rvert = 182$, $(-M-M)\cap U = \varnothing$, and all nested 3-colorings of $U$ and $M$ (including balanced rainbow $v_1+v_6$ on $C$). |
| `Sync27.lean` | `rowTable`, `synchronization` | All $27^3 = 19{,}683$ triples across both halves, proving every compatible accepted triple of length-$27$ closed walks (`t₁ = 13, t₂ = 14`) is identical at every step. |
| `BootstrapRecord.lean` | `le_ceilDiv_mul`, `div_mul_le_self`, `perron_2x2_lower_all_powers`, `round{0,1,2}_rates_ok`, `round{0,1,2}_matrix_ok`, `chain_continuity`, `round{0,1,2}_perron`, `record_margin_vs_prior` | All 12 conservative 30-digit rational `rateTest` inequalities, exact unrounded in-kernel computation of $L_0, L_1, L_2$, exact entrywise dominance $J_r \cdot (10^{1072} t_r^{964}) \le L_r \cdot (10^{12} t_{\text{den}}^{964})$, and all-powers Perron dominance $\exists v > 0,\ \forall k,\ (10^{12}+1)^k v \le J_r^k v$ across all three rounds $2 \to 2.229369141 \to 2.229715237 \to 2.2297157343$. |

## What Remains Analytic Paper Proof (Outside Lean)

The following arguments belong to `paper.tex` / `paper.pdf` (following Lu `arXiv:2611.30110` and Gu `f31ea166`) and remain outside these Lean proofs.

1. Random binary matrix pivot-set probability formulas and the two-sided mixed-line bit-reading argument (relying on width $\le 2$ blocks and distance-4 pivot decoding).
2. Fekete submultiplicative limit transfer for $F(x)$ and $\kappa(A)$, yielding $F(x)^b \ge \frac{C_4}{3}\eta b x F(B/(\eta b x))$ and the alphabet capacity inequalities $\kappa(U) \ge 64 + 128 q$, $\kappa(M) \ge N p$.
3. Grouping nested $27$-step closed walks into cap sets in $\mathbb{F}_3^{964n}$ and passing to $C_4 \ge \rho(K)^{1/964}$.

Erdős problem #142 remains open.
