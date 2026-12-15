# World-Record Ternary Cap-Set Growth Constant: $C_4 > 2.2297157343$

**Author:** Alexander Stephen Donahue · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · Independent Researcher, Spokane, Washington  
**Date:** 15 December 2026 · **License:** Apache-2.0

This directory contains the complete zero-Mathlib Lean 4.36.0 formalization, independent Python standard-library exact rational oracle, and publication-ready AMS-LaTeX white paper proving

$$C_4 = \lim_{n \to \infty} r(n)^{1/n} > \frac{22297157343}{10^{10}} = 2.2297157343,$$

surpassing Alex Gu's 14 December 2026 paper-and-Python bound (`2.229710563`) by $+5.1713 \times 10^{-6}$ and Wu v4's 14 December 2026 Lean 4.36.0 bound (`2.22969266`) by $+2.3074 \times 10^{-5}$.

## Three Stacked Innovations

1. **4-Block Width-$(2,2,2,2)$ Binary Flag Table at Residual Dimension $m = 4$** ([FlagTable2222.lean](FlagTable2222.lean)):
   - $625$ profiles, $477$ directed edges, exact integer mass $361{,}383{,}945{,}728$, prefix factor $31/32$,
   - $\eta = \frac{21880668589}{68719476736} = 0.318405634447\ldots$ ($+6.636 \times 10^{-4}$ over Wu v4/Gu).
2. **Globally Optimal $S \le 20$ Distance-4 Integer-Partition Pivot Code** ([PivotCodeS20.lean](PivotCodeS20.lean)):
   - $189$ codewords of maximum partition length $10$, proved globally optimal over all $2{,}714$ partitions of weight $\le 20$,
   - exact shift sum $584645/524288 = 1.1151218414\ldots$, yielding $B > 0.322033912$ for all $b \ge 126$ ($+1.303 \times 10^{-3}$ over Gu's $14$-plane code).
3. **Asymmetric 27-Step Closed-Walk Nesting with Separably Optimized Boundary Vectors** ([Sync27.lean](Sync27.lean), [BootstrapRecord.lean](BootstrapRecord.lean)):
   - $(t_1 = 13, t_2 = 14, L = 27)$, level dimension $964$ (smaller than Wu/Gu's $1000$),
   - exact 3-round rational bootstrap from $z_0 = 2 \to 2.229369141 \to 2.229715237 \to 2.2297157343$.

## Reproduce Every Check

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
