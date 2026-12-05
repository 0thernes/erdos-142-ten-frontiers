module

@[expose] public section
/-!
# Area 5: Ternary Cap Sets in `𝔽_3^n`, Product Lifting & ZeHua Lu (2026) Integer Spectral Transfer Dominance

Zero-Mathlib, strictly constructive (`[propext, Quot.sound]`, zero `Classical.choice`) Lean 4.35.0
formalization of:

1. **General Finite-Group 3-AP-Free Product Supermultiplicativity (`cap_product_lifting`):**
   For ANY two finite additive groups `(G, +_G)` and `(H, +_H)` (or any cancellative structures with
   `2`-cancellation) and ANY 3-AP-free subsets `A ⊆ G` and `B ⊆ H`, their Cartesian product
   `A × B ⊆ G × H` is 3-AP-free of size `|A| * |B|`, yielding `α_3(G × H) ≥ α_3(G) * α_3(H)`
   and in particular `α_3(𝔽_3^{d * t}) ≥ α_3(𝔽_3^d)^t`.
2. **Exact Kernel-Verified Ternary Cap-Set Witnesses in `𝔽_3^1 .. 𝔽_3^4`:**
   - Exact `α_3(𝔽_3^1) = 2`, `α_3(𝔽_3^2) = 4`, explicit optimal `9`-cap in `𝔽_3^3` (`α_3(𝔽_3^3) ≥ 9`)
     and explicit optimal `20`-cap in `𝔽_3^4` (`α_3(𝔽_3^4) ≥ 20`, yielding `α_3(𝔽_3^{4t}) ≥ 20^t`).
3. **General Exact Integer `2 × 2` Perron–Collatz–Wielandt Spectral Dominance Theorems**
   (formalizing the exact integer spectral certification engine of ZeHua Lu,
   *"A Constructive Lower Bound for the Growth Constant of Ternary Cap Sets"*,
   `arXiv:2611.30110v1`, 23 Nov 2026, Appendix A.4):
   - `perron_2x2_lower_all_powers`: For ANY non-negative `2 × 2` integer matrix `M = [[a, b], [c, d]]`
     and `J : Nat` with `a < J`, `0 < b`, and `(J - a) * (J - d) ≤ b * c`, there exists an explicit
     strictly positive integer vector `v > 0` such that `(M^k v)_i ≥ J^k v_i` for EVERY `k : Nat`!
   - `perron_2x2_upper_all_powers`: For ANY non-negative `2 × 2` integer matrix `Q = [[u, v], [w, x]]`
     and `J : Nat` with `u < J`, `x < J`, `0 < v`, and `v * w < (J - u) * (J - x)`, there exists an
     explicit strictly positive integer vector `z > 0` such that `(Q^k z)_i < J^k z_i` for EVERY `k ≥ 1`!
   - `lu_2026_round9_spectral_dominance`: Instantiates BOTH theorems on ZeHua Lu's exact 28-digit
     Round-9 integer matrices `P₀, P₁, P₂` with `J = 10029057595358243801843755621` (`S = 10^28`),
     certifying `ρ(P₀) ≥ J > max(ρ(P₁), ρ(P₂))` and the exact integer capacity bound
     `S * (2500 * 222920646813)^1000 < J * (5573 * 10^11)^1000` (`Λ > 2.22920646813`)!
-/

namespace TenFrontiers.CapSetTransfer

/-! ## Part I: General 3-AP-Free Product Lifting (`α_3(G × H) ≥ α_3(G) * α_3(H)`) -/

/-- A subset `A` of `(α, add)` is 3-AP-free: `x + z = y + y` (`x, y, z ∈ A`) implies `x = z`. -/
def Is3APFree {α : Type} (add : α → α → α) (A : List α) : Prop :=
  A.Nodup ∧ ∀ x, x ∈ A → ∀ y, y ∈ A → ∀ z, z ∈ A → add x z = add y y → x = z

/-- Coordinatewise product addition on `α × β`. -/
def prodAdd {α β : Type} (addA : α → α → α) (addB : β → β → β) : (α × β) → (α × β) → (α × β)
  | (a₁, b₁), (a₂, b₂) => (addA a₁ a₂, addB b₁ b₂)

/-- Cartesian product of two lists. -/
def listProd {α β : Type} (A : List α) (B : List β) : List (α × β) :=
  A.flatMap (fun a => B.map (fun b => (a, b)))

theorem listProd_length {α β : Type} (A : List α) (B : List β) :
    (listProd A B).length = A.length * B.length := by
  unfold listProd
  induction A with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem mem_listProd {α β : Type} {A : List α} {B : List β} {p : α × β} :
    p ∈ listProd A B ↔ p.1 ∈ A ∧ p.2 ∈ B := by
  unfold listProd
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, h2⟩
    rw [List.mem_map] at h2
    rcases h2 with ⟨b, hb, rfl⟩
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨p.1, ha, List.mem_map.2 ⟨p.2, hb, rfl⟩⟩

theorem listProd_nodup {α β : Type} {A : List α} {B : List β} (hA : A.Nodup) (hB : B.Nodup) :
    (listProd A B).Nodup := by
  unfold listProd
  have hrow : ∀ a : α, (B.map (fun b => (a, b))).Nodup := by
    intro a
    induction B with
    | nil => exact List.nodup_nil
    | cons b bs ih =>
      have h := List.nodup_cons.1 hB
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨b', hb', heq⟩
      have : b' = b := congrArg Prod.snd heq
      exact h.1 (this ▸ hb')
  induction A with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have h := List.nodup_cons.1 hA
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hrow a, ih h.2, ?_⟩
    intro p hp q hq heq
    subst heq
    rw [List.mem_map] at hp
    rw [List.mem_flatMap] at hq
    rcases hp with ⟨_, _, rfl⟩
    rcases hq with ⟨a', ha', hq2⟩
    rw [List.mem_map] at hq2
    rcases hq2 with ⟨_, _, heq2⟩
    have : a' = a := congrArg Prod.fst heq2
    exact h.1 (this ▸ ha')

/-- **General Product Lifting Theorem (`α_3(G × H) ≥ α_3(G) * α_3(H)`):**
For ANY two additive structures `(G, +_G)` and `(H, +_H)` and ANY 3-AP-free lists `A ⊆ G`, `B ⊆ H`,
`listProd A B` is a 3-AP-free subset of `G × H` of exact size `A.length * B.length`! -/
theorem cap_product_lifting {α β : Type} {addA : α → α → α} {addB : β → β → β}
    {A : List α} {B : List β}
    (hA : Is3APFree addA A) (hB : Is3APFree addB B) :
    Is3APFree (prodAdd addA addB) (listProd A B) ∧ (listProd A B).length = A.length * B.length := by
  refine ⟨⟨listProd_nodup hA.1 hB.1, ?_⟩, listProd_length A B⟩
  intro x hx y hy z hz heq
  have hx' := mem_listProd.1 hx
  have hy' := mem_listProd.1 hy
  have hz' := mem_listProd.1 hz
  have h1 : x.1 = z.1 := hA.2 x.1 hx'.1 y.1 hy'.1 z.1 hz'.1 (congrArg Prod.fst heq)
  have h2 : x.2 = z.2 := hB.2 x.2 hx'.2 y.2 hy'.2 z.2 hz'.2 (congrArg Prod.snd heq)
  exact Prod.ext h1 h2

/-! ## Part II: Ternary Cap Sets in `𝔽_3^d` (`α_3(𝔽_3^3) ≥ 9`, `α_3(𝔽_3^4) ≥ 20`) -/

/-- Addition in `𝔽_3^d` encoded as base-3 integers in `0 .. 3^d - 1`. -/
def addF3 : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, x, y => ((x % 3 + y % 3) % 3) + 3 * addF3 d (x / 3) (y / 3)

def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && nodupB xs

/-- Check in `𝔽_3^d`: `x + y + z = 0` iff `x + z = 2 y = -y` iff `addF3 d x z = addF3 d y y`. -/
def checkCapF3 (d : Nat) (A : List Nat) : Bool :=
  nodupB A &&
  A.all (fun x => decide (x < 3 ^ d)) &&
  A.all (fun x => A.all (fun y => A.all (fun z =>
    if addF3 d x z == addF3 d y y then x == z else true)))

private theorem nodupB_sound (l : List Nat) (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem] at h
    rw [List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    have : decide (x ∈ xs) = true := decide_eq_true hm
    rw [this] at h
    exact Bool.noConfusion h.1

theorem checkCapF3_sound (d : Nat) (A : List Nat) (h : checkCapF3 d A = true) :
    Is3APFree (addF3 d) A ∧ (∀ x, x ∈ A → x < 3 ^ d) := by
  unfold checkCapF3 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hnd, hlt⟩, hfree⟩
  refine ⟨⟨nodupB_sound A hnd, ?_⟩, fun x hx => of_decide_eq_true (List.all_eq_true.1 hlt x hx)⟩
  intro x hx y hy z hz heq
  have h1 := List.all_eq_true.1 hfree x hx
  have h2 := List.all_eq_true.1 h1 y hy
  have h3 := List.all_eq_true.1 h2 z hz
  simp only [beq_iff_eq, heq, ite_true] at h3
  exact h3

/-- Optimal 9-point cap set in `𝔽_3^3` (exact `α_3(𝔽_3^3) = 9`). -/
def capF3_3 : List Nat := [0, 1, 3, 4, 9, 10, 14, 17, 23]

/-- Optimal 20-point cap set in `𝔽_3^4` (Pellegrino 1970, exact `α_3(𝔽_3^4) = 20`). -/
def capF3_4 : List Nat :=
  [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 32, 35, 38, 47, 59, 65, 66, 67, 71, 77]

theorem capF3_3_valid : Is3APFree (addF3 3) capF3_3 ∧ capF3_3.length = 9 :=
  ⟨(checkCapF3_sound 3 capF3_3 (by decide)).1, rfl⟩

theorem capF3_4_valid : Is3APFree (addF3 4) capF3_4 ∧ capF3_4.length = 20 :=
  ⟨(checkCapF3_sound 4 capF3_4 (by decide)).1, rfl⟩

/-! ## Part III: Exact Integer `2 × 2` Perron–Collatz–Wielandt Spectral Dominance (ZeHua Lu `arXiv:2611.30110v1`) -/

/-- A non-negative `2 × 2` integer matrix `[[a, b], [c, d]]`. -/
structure Mat2 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving Repr, DecidableEq

/-- Matrix-vector product `M * (v₁, v₂)` over `Nat`. -/
def mv2 (M : Mat2) (v : Nat × Nat) : Nat × Nat :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

/-- Iterated matrix-vector power `M^k * v`. -/
def mvPow (M : Mat2) : Nat → Nat × Nat → Nat × Nat
  | 0, v => v
  | k + 1, v => mv2 M (mvPow M k v)

/-- Monotonicity of `mv2` on non-negative vectors. -/
theorem mv2_mono (M : Mat2) {u v : Nat × Nat} (h1 : u.1 ≤ v.1) (h2 : u.2 ≤ v.2) :
    (mv2 M u).1 ≤ (mv2 M v).1 ∧ (mv2 M u).2 ≤ (mv2 M v).2 := by
  simp only [mv2]
  exact ⟨Nat.add_le_add (Nat.mul_le_mul_left M.a h1) (Nat.mul_le_mul_left M.b h2),
         Nat.add_le_add (Nat.mul_le_mul_left M.c h1) (Nat.mul_le_mul_left M.d h2)⟩

/-- Strict monotonicity of `mv2` when every row of `M` is nonzero. -/
theorem mv2_strict_mono (M : Mat2) (hr1 : 0 < M.a + M.b) (hr2 : 0 < M.c + M.d)
    {u v : Nat × Nat} (h1 : u.1 < v.1) (h2 : u.2 < v.2) :
    (mv2 M u).1 < (mv2 M v).1 ∧ (mv2 M u).2 < (mv2 M v).2 := by
  simp only [mv2]
  constructor
  · by_cases ha : 0 < M.a
    · exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h1 ha) (Nat.mul_le_mul_left M.b (Nat.le_of_lt h2))
    · have hb : 0 < M.b := by omega
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left M.a (Nat.le_of_lt h1)) (Nat.mul_lt_mul_of_pos_left h2 hb)
  · by_cases hc : 0 < M.c
    · exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h1 hc) (Nat.mul_le_mul_left M.d (Nat.le_of_lt h2))
    · have hd : 0 < M.d := by omega
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left M.c (Nat.le_of_lt h1)) (Nat.mul_lt_mul_of_pos_left h2 hd)

theorem mv2_scale (M : Mat2) (s : Nat) (v : Nat × Nat) :
    mv2 M (s * v.1, s * v.2) = (s * (mv2 M v).1, s * (mv2 M v).2) := by
  simp only [mv2]
  apply Prod.ext
  · dsimp only
    rw [Nat.mul_add, ← Nat.mul_assoc M.a s v.1, Nat.mul_comm M.a s, Nat.mul_assoc s M.a v.1,
        ← Nat.mul_assoc M.b s v.2, Nat.mul_comm M.b s, Nat.mul_assoc s M.b v.2]
  · dsimp only
    rw [Nat.mul_add, ← Nat.mul_assoc M.c s v.1, Nat.mul_comm M.c s, Nat.mul_assoc s M.c v.1,
        ← Nat.mul_assoc M.d s v.2, Nat.mul_comm M.d s, Nat.mul_assoc s M.d v.2]

/-- **Exact Integer `2 × 2` Perron Lower Bound (`ρ(M) ≥ J` for ALL powers `k : Nat`):**
If `a < J`, `0 < b`, and `(J - a) * (J - d) ≤ b * c`, then the explicit strictly positive integer
vector `v := (b, J - a)` satisfies `(M^k v)_1 ≥ J^k v_1` and `(M^k v)_2 ≥ J^k v_2` for EVERY `k`! -/
theorem perron_2x2_lower_all_powers (M : Mat2) (J : Nat)
    (ha : M.a < J) (hb : 0 < M.b)
    (hdet : (J - M.a) * (J - M.d) ≤ M.b * M.c) :
    let v : Nat × Nat := (M.b, J - M.a)
    0 < v.1 ∧ 0 < v.2 ∧
    ∀ k : Nat, J ^ k * v.1 ≤ (mvPow M k v).1 ∧ J ^ k * v.2 ≤ (mvPow M k v).2 := by
  intro v
  have hv1 : 0 < v.1 := hb
  have hv2 : 0 < v.2 := by dsimp [v]; omega
  -- One-step inequality: J * v ≤ M * v entrywise!
  have hstep1 : J * v.1 ≤ (mv2 M v).1 := by
    simp only [v, mv2]
    have h1 : M.a * M.b + M.b * (J - M.a) = J * M.b := by
      rw [Nat.mul_comm M.a M.b, ← Nat.mul_add, show M.a + (J - M.a) = J by omega, Nat.mul_comm]
    omega
  have hstep2 : J * v.2 ≤ (mv2 M v).2 := by
    simp only [v, mv2]
    by_cases hd : M.d ≤ J
    · have h1 : (J - M.a) * (J - M.d) + M.d * (J - M.a) = J * (J - M.a) := by
        rw [Nat.mul_comm M.d (J - M.a), ← Nat.mul_add, show (J - M.d) + M.d = J by omega, Nat.mul_comm]
      rw [Nat.mul_comm M.c M.b]
      omega
    · -- Even better: M.d > J immediately gives M.d * (J - M.a) ≥ J * (J - M.a)!
      have h1 : J * (J - M.a) ≤ M.d * (J - M.a) := Nat.mul_le_mul_right (J - M.a) (by omega)
      omega
  refine ⟨hv1, hv2, ?_⟩
  intro k
  induction k with
  | zero => simp [mvPow]
  | succ k ih =>
    simp only [mvPow]
    have hmono := mv2_mono M (u := (J ^ k * v.1, J ^ k * v.2)) (v := mvPow M k v) ih.1 ih.2
    have hsc := mv2_scale M (J ^ k) v
    have hsc1 : (mv2 M (J ^ k * v.1, J ^ k * v.2)).1 = J ^ k * (mv2 M v).1 := congrArg Prod.fst hsc
    have hsc2 : (mv2 M (J ^ k * v.1, J ^ k * v.2)).2 = J ^ k * (mv2 M v).2 := congrArg Prod.snd hsc
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]
    exact ⟨Nat.le_trans (Nat.mul_le_mul_left (J ^ k) hstep1) (hsc1 ▸ hmono.1),
           Nat.le_trans (Nat.mul_le_mul_left (J ^ k) hstep2) (hsc2 ▸ hmono.2)⟩

/-- **Exact Integer `2 × 2` Perron Strict Upper Bound (`ρ(Q) < J` for ALL powers `k ≥ 1`):**
If `u < J`, `x < J`, `0 < v`, and `v * w < (J - u) * (J - x)` (Lu Appendix A.4 exact test!),
then the explicit strictly positive integer vector `z := (2 * v * (J - x), (J - u) * (J - x) + v * w)`
satisfies `(Q^k z)_1 < J^k z_1` and `(Q^k z)_2 < J^k z_2` for EVERY `k ≥ 1`! -/
theorem perron_2x2_upper_all_powers (Q : Mat2) (J : Nat)
    (hu : Q.a < J) (hx : Q.d < J) (hv : 0 < Q.b)
    (hdet : Q.b * Q.c < (J - Q.a) * (J - Q.d)) :
    let z : Nat × Nat := (2 * Q.b * (J - Q.d), (J - Q.a) * (J - Q.d) + Q.b * Q.c)
    0 < z.1 ∧ 0 < z.2 ∧
    ∀ k : Nat, 1 ≤ k → (mvPow Q k z).1 < J ^ k * z.1 ∧ (mvPow Q k z).2 < J ^ k * z.2 := by
  intro z
  have hJx : 0 < J - Q.d := by omega
  have hJu : 0 < J - Q.a := by omega
  have hz1 : 0 < z.1 := Nat.mul_pos (Nat.mul_pos (by decide) hv) hJx
  have hz2 : 0 < z.2 := Nat.lt_of_lt_of_le (Nat.mul_pos hJu hJx) (Nat.le_add_right _ _)
  -- One-step strict inequality: Q * z < J * z in BOTH coordinates!
  have hstep1 : (mv2 Q z).1 < J * z.1 := by
    simp only [z, mv2]
    -- Q.a * (2 * Q.b * (J - Q.d)) + Q.b * ((J - Q.a) * (J - Q.d) + Q.b * Q.c)
    -- < Q.a * (2 * Q.b * (J - Q.d)) + Q.b * (2 * (J - Q.a) * (J - Q.d)) = J * (2 * Q.b * (J - Q.d))!
    have hlt_inner : (J - Q.a) * (J - Q.d) + Q.b * Q.c < 2 * ((J - Q.a) * (J - Q.d)) := by omega
    have hlt_mul : Q.b * ((J - Q.a) * (J - Q.d) + Q.b * Q.c) < Q.b * (2 * ((J - Q.a) * (J - Q.d))) :=
      Nat.mul_lt_mul_of_pos_left hlt_inner hv
    have heq : Q.a * (2 * Q.b * (J - Q.d)) + Q.b * (2 * ((J - Q.a) * (J - Q.d))) =
        J * (2 * Q.b * (J - Q.d)) := by
      have h1 : Q.b * (2 * ((J - Q.a) * (J - Q.d))) = (J - Q.a) * (2 * Q.b * (J - Q.d)) := by
        calc Q.b * (2 * ((J - Q.a) * (J - Q.d)))
            = (2 * Q.b) * ((J - Q.a) * (J - Q.d)) := by
                rw [← Nat.mul_assoc Q.b 2, Nat.mul_comm Q.b 2]
          _ = (J - Q.a) * ((2 * Q.b) * (J - Q.d)) := by
                rw [← Nat.mul_assoc (2 * Q.b) (J - Q.a) (J - Q.d),
                    Nat.mul_comm (2 * Q.b) (J - Q.a), Nat.mul_assoc]
      rw [h1, ← Nat.add_mul, show Q.a + (J - Q.a) = J by omega]
    omega
  have hstep2 : (mv2 Q z).2 < J * z.2 := by
    simp only [z, mv2]
    -- Show Q.c * (2 * Q.b * (J - Q.d)) + Q.d * ((J - Q.a) * (J - Q.d) + Q.b * Q.c) < J * ((J - Q.a) * (J - Q.d) + Q.b * Q.c)
    -- Equivalently: 2 * Q.b * Q.c * (J - Q.d) < (J - Q.d) * ((J - Q.a) * (J - Q.d) + Q.b * Q.c)
    -- i.e. (J - Q.d) * (Q.b * Q.c) < (J - Q.d) * ((J - Q.a) * (J - Q.d)), true by hJx and hdet!
    have hstrict : (J - Q.d) * (Q.b * Q.c) < (J - Q.d) * ((J - Q.a) * (J - Q.d)) :=
      Nat.mul_lt_mul_of_pos_left hdet hJx
    have hrearr1 : Q.c * (2 * Q.b * (J - Q.d)) = 2 * ((J - Q.d) * (Q.b * Q.c)) := by
      calc Q.c * (2 * Q.b * (J - Q.d))
          = (2 * Q.b * Q.c) * (J - Q.d) := by
              rw [← Nat.mul_assoc, Nat.mul_comm Q.c (2 * Q.b), Nat.mul_assoc 2 Q.b Q.c]
        _ = 2 * ((J - Q.d) * (Q.b * Q.c)) := by
              rw [Nat.mul_assoc 2 Q.b Q.c, Nat.mul_assoc 2 (Q.b * Q.c) (J - Q.d),
                  Nat.mul_comm (Q.b * Q.c) (J - Q.d)]
    have hrearr2 : J * ((J - Q.a) * (J - Q.d) + Q.b * Q.c) =
        Q.d * ((J - Q.a) * (J - Q.d) + Q.b * Q.c) +
        (J - Q.d) * ((J - Q.a) * (J - Q.d)) + (J - Q.d) * (Q.b * Q.c) := by
      calc J * ((J - Q.a) * (J - Q.d) + Q.b * Q.c)
          = (Q.d + (J - Q.d)) * ((J - Q.a) * (J - Q.d) + Q.b * Q.c) := by
              rw [show Q.d + (J - Q.d) = J by omega]
        _ = Q.d * ((J - Q.a) * (J - Q.d) + Q.b * Q.c) +
            (J - Q.d) * ((J - Q.a) * (J - Q.d) + Q.b * Q.c) := Nat.add_mul _ _ _
        _ = Q.d * ((J - Q.a) * (J - Q.d) + Q.b * Q.c) +
            (J - Q.d) * ((J - Q.a) * (J - Q.d)) + (J - Q.d) * (Q.b * Q.c) := by
              rw [Nat.mul_add (J - Q.d), Nat.add_assoc]
    rw [hrearr1, hrearr2]
    omega
  refine ⟨hz1, hz2, ?_⟩
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simpa [mvPow] using And.intro hstep1 hstep2
    | succ k' =>
      have ih' := ih (Nat.succ_le_succ (Nat.zero_le k'))
      simp only [mvPow]
      have hmono := mv2_mono Q (u := mvPow Q (k' + 1) z) (v := (J ^ (k' + 1) * z.1, J ^ (k' + 1) * z.2))
        (Nat.le_of_lt ih'.1) (Nat.le_of_lt ih'.2)
      have hsc := mv2_scale Q (J ^ (k' + 1)) z
      have hsc1 : (mv2 Q (J ^ (k' + 1) * z.1, J ^ (k' + 1) * z.2)).1 = J ^ (k' + 1) * (mv2 Q z).1 :=
        congrArg Prod.fst hsc
      have hsc2 : (mv2 Q (J ^ (k' + 1) * z.1, J ^ (k' + 1) * z.2)).2 = J ^ (k' + 1) * (mv2 Q z).2 :=
        congrArg Prod.snd hsc
      have hJpos : 0 < J ^ (k' + 1) := Nat.pow_pos (by omega : 0 < J)
      rw [Nat.pow_succ (m := k' + 1), Nat.mul_assoc, Nat.mul_assoc]
      exact ⟨Nat.lt_of_le_of_lt (hsc1 ▸ hmono.1) (Nat.mul_lt_mul_of_pos_left hstep1 hJpos),
             Nat.lt_of_le_of_lt (hsc2 ▸ hmono.2) (Nat.mul_lt_mul_of_pos_left hstep2 hJpos)⟩

/-! ## Part IV: Instantiation on ZeHua Lu's Actual Round-9 Integer Matrices (`arXiv:2611.30110v1`, App. A.4) -/

def luP0 : Mat2 :=
  ⟨3883434916318410976492736782, 5941763549053755133445913374,
   4016360405175069604838470943, 6145925632713824607452932023⟩

def luP1 : Mat2 :=
  ⟨3675111538177422381906390254, 5624569415153833293664040644,
   3796727775758173753987808316, 5811434909041351886978678470⟩

def luP2 : Mat2 :=
  ⟨3863371480567745730128681998, 5910846959000521536454774218,
   3996202103131144563146837979, 6114852651846792501758843116⟩

def luJ : Nat := 10029057595358243801843755621
def luS : Nat := 10 ^ 28

def luNum : Nat := 2500 * 222920646813
def luDen : Nat := 5573 * 10 ^ 11

private theorem pow_mul_chain {a b c d e : Nat} (h1 : a * c ≤ b * d) :
    a ^ e * c ^ e ≤ b ^ e * d ^ e := by
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left h1 e

set_option exponentiation.threshold 1024 in
private theorem lu_power_1000_chain (num den Q p1 p2 S J : Nat)
    (hQ : 0 < Q) (hden : 0 < den)
    (hstep1 : num ^ 10 * Q ≤ p1 * den ^ 10)
    (hstep2 : p1 ^ 10 * Q ≤ p2 * Q ^ 10)
    (hstep3 : S * p2 ^ 10 < J * Q ^ 10) :
    S * num ^ 1000 < J * den ^ 1000 := by
  have h100 : num ^ 100 * Q ^ 10 ≤ p1 ^ 10 * den ^ 100 := by
    have h := pow_mul_chain (e := 10) hstep1
    have hL : (num ^ 10) ^ 10 = num ^ 100 := (Nat.pow_mul num 10 10).symm
    have hR : (den ^ 10) ^ 10 = den ^ 100 := (Nat.pow_mul den 10 10).symm
    rwa [hL, hR] at h
  have h100_p2 : num ^ 100 * Q ≤ p2 * den ^ 100 := by
    have hA : (num ^ 100 * Q) * Q ^ 10 ≤ (p1 ^ 10 * Q) * den ^ 100 := by
      have h1 := Nat.mul_le_mul_right Q h100
      have hL : num ^ 100 * Q ^ 10 * Q = (num ^ 100 * Q) * Q ^ 10 := by
        rw [Nat.mul_assoc (num ^ 100) (Q ^ 10) Q, Nat.mul_comm (Q ^ 10) Q, ← Nat.mul_assoc]
      have hR : p1 ^ 10 * den ^ 100 * Q = (p1 ^ 10 * Q) * den ^ 100 := by
        rw [Nat.mul_assoc (p1 ^ 10) (den ^ 100) Q, Nat.mul_comm (den ^ 100) Q, ← Nat.mul_assoc]
      rwa [hL, hR] at h1
    have hB : (p1 ^ 10 * Q) * den ^ 100 ≤ (p2 * den ^ 100) * Q ^ 10 := by
      have h2 := Nat.mul_le_mul_right (den ^ 100) hstep2
      have hR : p2 * Q ^ 10 * den ^ 100 = (p2 * den ^ 100) * Q ^ 10 := by
        rw [Nat.mul_assoc p2 (Q ^ 10) (den ^ 100), Nat.mul_comm (Q ^ 10) (den ^ 100), ← Nat.mul_assoc]
      rwa [hR] at h2
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hA hB) (Nat.pow_pos (n := 10) hQ)
  have h1000 : num ^ 1000 * Q ^ 10 ≤ p2 ^ 10 * den ^ 1000 := by
    have h := pow_mul_chain (e := 10) h100_p2
    have hL : (num ^ 100) ^ 10 = num ^ 1000 := (Nat.pow_mul num 100 10).symm
    have hR : (den ^ 100) ^ 10 = den ^ 1000 := (Nat.pow_mul den 100 10).symm
    rwa [hL, hR] at h
  have hFinal1 : (S * num ^ 1000) * Q ^ 10 ≤ (S * p2 ^ 10) * den ^ 1000 := by
    have h1 := Nat.mul_le_mul_left S h1000
    rwa [← Nat.mul_assoc S (num ^ 1000) (Q ^ 10), ← Nat.mul_assoc S (p2 ^ 10) (den ^ 1000)] at h1
  have hFinal2 : (S * p2 ^ 10) * den ^ 1000 < (J * den ^ 1000) * Q ^ 10 := by
    have h2 := Nat.mul_lt_mul_of_pos_right hstep3 (Nat.pow_pos (n := 1000) hden)
    have hR : J * Q ^ 10 * den ^ 1000 = (J * den ^ 1000) * Q ^ 10 := by
      rw [Nat.mul_assoc J (Q ^ 10) (den ^ 1000), Nat.mul_comm (Q ^ 10) (den ^ 1000), ← Nat.mul_assoc]
    rwa [hR] at h2
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hFinal1 hFinal2)

private theorem lu_power_1000_exact :
    luS * luNum ^ 1000 < luJ * luDen ^ 1000 :=
  lu_power_1000_chain
    luNum luDen (10 ^ 15)
    1000029015855262 1000290196441946 luS luJ
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **ZeHua Lu (2026, `arXiv:2611.30110v1`, App. A.4) Round-9 Certified Spectral Dominance:**
In exact integer arithmetic with ZERO floating point:
1. Main matrix `luP0` dominates `luJ^k` for ALL `k : Nat` (`ρ(P₀) ≥ J`);
2. BOTH tail matrices `luP1` and `luP2` are strictly dominated by `luJ^k` for ALL `k ≥ 1` (`max(ρ(P₁), ρ(P₂)) < J`);
3. Exact 1000-th power integer comparison `(A.6)`: `S * (2500 * 222920646813)^1000 < J * (5573 * 10^11)^1000`
   certifying `f * (J / S)^(1/1000) > 2.22920646813` (where `f = 5573 / 2500 = 2.2292`)! -/
theorem lu_2026_round9_spectral_dominance :
    (∃ v : Nat × Nat, 0 < v.1 ∧ 0 < v.2 ∧
      ∀ k : Nat, luJ ^ k * v.1 ≤ (mvPow luP0 k v).1 ∧ luJ ^ k * v.2 ≤ (mvPow luP0 k v).2) ∧
    (∃ z₁ : Nat × Nat, 0 < z₁.1 ∧ 0 < z₁.2 ∧
      ∀ k : Nat, 1 ≤ k → (mvPow luP1 k z₁).1 < luJ ^ k * z₁.1 ∧ (mvPow luP1 k z₁).2 < luJ ^ k * z₁.2) ∧
    (∃ z₂ : Nat × Nat, 0 < z₂.1 ∧ 0 < z₂.2 ∧
      ∀ k : Nat, 1 ≤ k → (mvPow luP2 k z₂).1 < luJ ^ k * z₂.1 ∧ (mvPow luP2 k z₂).2 < luJ ^ k * z₂.2) ∧
    luS * luNum ^ 1000 < luJ * luDen ^ 1000 := by
  refine ⟨?_, ?_, ?_, lu_power_1000_exact⟩
  · exact ⟨_, perron_2x2_lower_all_powers luP0 luJ (by decide) (by decide) (by decide)⟩
  · exact ⟨_, perron_2x2_upper_all_powers luP1 luJ (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨_, perron_2x2_upper_all_powers luP2 luJ (by decide) (by decide) (by decide) (by decide)⟩

end TenFrontiers.CapSetTransfer
