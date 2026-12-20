# A 27-step construction for the ternary cap-set growth constant

**Correction to Table 2.** The earlier manuscript used different values for all 12 rates and all six weights. For example, the last X was printed as 161.66858735. Both implementations use 161.66482786. The corrected table retains all three targets and matrices. The Python replay compares each rational parameter and all 12 matrix entries in the TeX, Lean and Python files. It rejects the former X and a one-unit change in a Lean numerator. This checks the input data independently of the analytic assumptions.

**Author:** Alexander Stephen Donahue · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · Independent Researcher, Spokane, Washington  
**Date:** 15 December 2026 · **License:** Apache-2.0

The [paper](paper.pdf) proposes $C_4 > 22297157343/10^{10} = 2.2297157343$ for the ternary cap-set growth constant. The five Lean modules verify the finite data, synchronization and matrix inequalities below. The [exact Python checker](verify.py) independently checks the supplied numerical data and two deliberate corruptions.

The [verification scope](STATEMENT_FIDELITY.md) separates those results from the paper’s probability estimates, construction of cap sets from walks and passage to the asymptotic limit. The displayed lower bound relies on those arguments. The integer comparisons in `record_margin_vs_prior` concern two specified numbers and cannot establish priority.

## Ingredients checked in Lean

1. **4-Block Width-$(2,2,2,2)$ Binary Flag Table at Residual Dimension $m = 4$** ([FlagTable2222.lean](FlagTable2222.lean)):
   - $625$ profiles, $477$ directed edges, exact integer mass $361{,}383{,}945{,}728$, prefix factor $31/32$,
   - $\eta = \frac{21880668589}{68719476736} = 0.318405634447\ldots$.
2. **Explicit $S \le 20$ Distance-4 Integer-Partition Pivot Code** ([PivotCodeS20.lean](PivotCodeS20.lean)):
   - The checker verifies the 189 supplied codewords, their pairwise distances and the exact shift sum $584645/524288$. The revision makes no optimality claim.
   - `checkB126` verifies the rational inequality at $b=126$. The [paper argument](paper.tex) uses monotonicity to extend the estimate to $b ≥ 126$.
3. **Asymmetric 27-step closed walks** ([Sync27.lean](Sync27.lean), [BootstrapRecord.lean](BootstrapRecord.lean)):
   - $(t_1 = 13, t_2 = 14, L = 27)$, level dimension $964$,
   - exact 3-round rational bootstrap from $z_0 = 2 \to 2.229369141 \to 2.229715237 \to 2.2297157343$.

## Replay the finite checks from this directory

```bash
# 1. Standalone Python standard-library exact rational oracle + negative tamper controls
python3 -I -B verify.py

# 2. All five zero-Mathlib Lean 4.36.0 modules (zero sorry, zero native_decide, standard axioms)
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true FlagTable2222.lean
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true PivotCodeS20.lean
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true Alphabets7D.lean
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true Sync27.lean
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true BootstrapRecord.lean
```

See [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md), [AXIOMS.txt](AXIOMS.txt), and [paper.pdf](paper.pdf) for the exact scope boundary between Lean-checked finite/algebraic/spectral theorems and the analytic paper transfer.
