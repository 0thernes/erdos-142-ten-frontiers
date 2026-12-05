module

import TenFrontiers

@[expose] public section

/-!
# Palomar Solution Surface — Erdős #142 Ten External Frontiers (Zero-Mathlib Lean 4.35.0)
Zero-`sorry`, zero-`Classical.choice` (`[propext, Quot.sound]`) proofs of all 13 flagship
theorems specified in `PalomarChallenge.lean`, backed by `TenFrontiers.*`.
-/

namespace TenFrontiers.Palomar

/-! ### Area 1: Fourier-Free L² Density Increment & Varnavides Counting -/
def sumNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with | 0 => 0 | k + 1 => sumNat k f + f k
def cardOn (N : Nat) (A : Nat → Bool) : Nat := sumNat N (fun x => if A x then 1 else 0)
def count3APs (N : Nat) (A : Nat → Bool) : Nat :=
  sumNat N (fun d0 => let d := d0 + 1
    sumNat N (fun x => if x + 2 * d < N && A x && A (x + d) && A (x + 2 * d) then 1 else 0))

/-! ### Area 2: Elsholtz–Roth Block Induction & `T₃(1/8, 2/5)` -/
def addMod (Q a b : Nat) : Nat := (a + b) % (4 * Q)
def prodAdd {α : Type} (Q : Nat) (add : α → α → α) : (α × Nat) → (α × Nat) → (α × Nat)
  | (a₁, t₁), (a₂, t₂) => (add a₁ a₂, addMod Q t₁ t₂)
def NonMidpointReducible {α : Type} (add : α → α → α) (S : α → Prop) : Prop :=
  ∀ T : List α, T ≠ [] → (∀ x, x ∈ T → S x) →
    ∃ y, y ∈ T ∧ ∀ x, x ∈ T → ∀ z, z ∈ T → x ≠ z → add x z ≠ add y y
structure IsBlock {α : Type} (Q : Nat) (add : α → α → α) (B : α → Nat → Prop) : Prop where
  level_lt : ∀ x t, B x t → t < 3 * Q
  no_wrap : ∀ x tx y ty z tz, B x tx → B y ty → B z tz → tx + tz = 2 * ty + 4 * Q → add x z ≠ add y y
  slices_red : ∀ t, t < 3 * Q → NonMidpointReducible add (fun x => B x t)
def BPlus {α : Type} (Q : Nat) (B : α → Nat → Prop) (F : α → Prop) (β : Nat) : (α × Nat) → Nat → Prop
  | (x', t), w =>
    (Q ≤ w ∧ w < 3 * Q ∧ B x' t ∧ w + β ≤ t + 2 * Q) ∨
    (w < Q ∧ t < 4 * Q ∧ let τ := t % (2 * Q)
      w + β ≤ τ + Q ∧ τ < w + β ∧ (if τ < Q then B x' τ else F x'))
def F1 (Q u : Nat) : Prop := u < 4 * Q ∧ u % (2 * Q) < Q
def EBlock (Q γ u s : Nat) : Prop :=
  (s < Q ∧ u < 4 * Q ∧ u % (2 * Q) < Q ∧ u % (2 * Q) + γ < s + 2 * Q) ∨
  (Q ≤ s ∧ s < 3 * Q ∧ s ≤ u + γ ∧ u < 2 * Q)
def T3Block (Q β γ : Nat) : (Nat × Nat) → Nat → Prop := BPlus Q (EBlock Q γ) (F1 Q) β
def inEBool (Q γ u s : Nat) : Bool :=
  (s < Q && u < 4 * Q && u % (2 * Q) < Q && u % (2 * Q) + γ < s + 2 * Q) ||
  (Q ≤ s && s < 3 * Q && s ≤ u + γ && u < 2 * Q)
def inT3Bool (Q β γ u s w : Nat) : Bool :=
  (Q ≤ w && w < 3 * Q && inEBool Q γ u s && w + β ≤ s + 2 * Q) ||
  (w < Q && s < 4 * Q && let τ := s % (2 * Q)
    w + β ≤ τ + Q && τ < w + β && (if τ < Q then inEBool Q γ u τ else u < 4 * Q && u % (2 * Q) < Q))
def countRangeBool (n : Nat) (p : Nat → Bool) : Nat :=
  match n with | 0 => 0 | k + 1 => countRangeBool k p + if p k then 1 else 0

/-! ### Area 3: Slice Rank Obstruction (`k = 4`) & General `ℓ_{2m}`-Sphere `(2m+1)`-AP-Freeness -/
structure FieldOps (F : Type) [DecidableEq F] where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  one_ne_zero : one ≠ zero
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
def fsum {F α : Type} [DecidableEq F] (K : FieldOps F) (l : List α) (f : α → F) : F :=
  match l with | [] => K.zero | x :: xs => K.add (f x) (fsum K xs f)
structure FinAbGroup (G : Type) [DecidableEq G] where
  elems : List G
  nodup : elems.Nodup
  complete : ∀ x : G, x ∈ elems
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
def phi4AP {G : Type} [DecidableEq G] (A : FinAbGroup G) (p : G × G) : G × G :=
  (A.add (A.add p.2 p.2) (A.neg p.1), A.add (A.add (A.add p.2 p.2) p.2) (A.neg (A.add p.1 p.1)))
inductive FourSlice (G F : Type) where
  | dir0 (f : G → F) (H : G → G → G → F)
  | dir1 (f : G → F) (H : G → G → G → F)
  | dir2 (f : G → F) (H : G → G → G → F)
  | dir3 (f : G → F) (H : G → G → G → F)
def evalSlice {G F : Type} [DecidableEq F] (K : FieldOps F) : FourSlice G F → G → G → G → G → F
  | .dir0 f H, x₁, x₂, x₃, x₄ => K.mul (f x₁) (H x₂ x₃ x₄)
  | .dir1 f H, x₁, x₂, x₃, x₄ => K.mul (f x₂) (H x₁ x₃ x₄)
  | .dir2 f H, x₁, x₂, x₃, x₄ => K.mul (f x₃) (H x₁ x₂ x₄)
  | .dir3 f H, x₁, x₂, x₃, x₄ => K.mul (f x₄) (H x₁ x₂ x₃)
def IsFaithful4APTensor {G F : Type} [DecidableEq G] [DecidableEq F]
    (A : FinAbGroup G) (K : FieldOps F) (S : G → G → G → G → F) : Prop :=
  ∀ x₁ x₂ x₃ x₄ : G, S x₁ x₂ x₃ x₄ ≠ K.zero ↔ (x₃, x₄) = phi4AP A (x₁, x₂)
def HasSliceRankAtMost {G F : Type} [DecidableEq F] (K : FieldOps F)
    (S : G → G → G → G → F) (R : Nat) : Prop :=
  ∃ slices : List (FourSlice G F), slices.length ≤ R ∧
    ∀ x₁ x₂ x₃ x₄ : G, S x₁ x₂ x₃ x₄ = fsum K slices (fun s => evalSlice K s x₁ x₂ x₃ x₄)
def intSum (d : Nat) (f : Nat → Int) : Int :=
  match d with | 0 => 0 | k + 1 => intSum k f + f k

/-! ### Area 4: Counting `k`-AP-Free Subsets `I_k(N)` -/
def isKAPFreeMaskB (N k mask : Nat) : Bool :=
  (List.range N).all (fun d0 => let d := d0 + 1
    (List.range N).all (fun a =>
      if a + (k - 1) * d < N then !((List.range k).all (fun i => mask.testBit (a + i * d))) else true))
def countBelow (M : Nat) (p : Nat → Bool) : Nat :=
  match M with | 0 => 0 | n + 1 => countBelow n p + if p n then 1 else 0
def countKAPFree (N k : Nat) : Nat := countBelow (2 ^ N) (isKAPFreeMaskB N k)

/-! ### Area 5: Cap Set Transfer Matrix Spectral Dominance (ZeHua Lu 2026) -/
structure Mat2 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving Repr, DecidableEq
def mv2 (M : Mat2) (v : Nat × Nat) : Nat × Nat := (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)
def mvPow (M : Mat2) : Nat → Nat × Nat → Nat × Nat
  | 0, v => v | k + 1, v => mv2 M (mvPow M k v)
def luP0 : Mat2 := ⟨3883434916318410976492736782, 5941763549053755133445913374,
                    4016360405175069604838470943, 6145925632713824607452932023⟩
def luP1 : Mat2 := ⟨3675111538177422381906390254, 5624569415153833293664040644,
                    3796727775758173753987808316, 5811434909041351886978678470⟩
def luP2 : Mat2 := ⟨3863371480567745730128681998, 5910846959000521536454774218,
                    3996202103131144563146837979, 6114852651846792501758843116⟩
def luJ : Nat := 10029057595358243801843755621
def luS : Nat := 10 ^ 28
def luNum : Nat := 2500 * 222920646813
def luDen : Nat := 5573 * 10 ^ 11

/-! ### Area 6: Non-Abelian `k`-APs & Class-2 Nilpotent Baer Transfer (Sabatini 2026) -/
structure GroupOps (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one
def gPow {G : Type} (gr : GroupOps G) (x : G) : Nat → G
  | 0 => gr.one | n + 1 => gr.mul (gPow gr x n) x
def IsKAPFreeGrp {G : Type} (gr : GroupOps G) (k : Nat) (A : G → Prop) : Prop :=
  ¬ ∃ a d : G, (∀ i, i < k → A (gr.mul a (gPow gr d i))) ∧
    (∀ i j, i < k → j < k → i ≠ j → gr.mul a (gPow gr d i) ≠ gr.mul a (gPow gr d j))
structure FinGroup (G : Type) [DecidableEq G] extends GroupOps G where
  elems : List G
  nodup : elems.Nodup
  complete : ∀ x : G, x ∈ elems
structure Class2Group (H : Type) extends GroupOps H where
  comm_central : ∀ a b x : H,
    mul (mul (mul (inv a) (inv b)) (mul a b)) x = mul x (mul (mul (inv a) (inv b)) (mul a b))

/-! ### Areas 7, 8, 9: Exact `r_3(N)`, Modular 3-AP Saturation (`ℤ_m`), Biased `(1:q)` Games -/
def Is3APFree (N : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ (∀ x ∈ A, x < N) ∧ ∀ a d : Nat, 0 < d → a ∈ A → a + d ∈ A → a + 2 * d ∉ A
def IsExactR3 (N B : Nat) : Prop :=
  (∀ A : List Nat, Is3APFree N A → A.length ≤ B) ∧ ∃ W : List Nat, Is3APFree N W ∧ W.length = B
def Complete3APFreeZm (m : Nat) (A : List Nat) : Prop :=
  (A.Nodup ∧ (∀ x, x ∈ A → x < m) ∧
    ∀ x, x ∈ A → ∀ y, y ∈ A → ∀ z, z ∈ A → x ≠ y → y ≠ z → x ≠ z → (x + z) % m ≠ (2 * y) % m) ∧
  ∀ w, w < m → w ∉ A →
    ∃ a, a ∈ A ∧ ∃ b, b ∈ A ∧ a ≠ b ∧ ((a + w) % m = (2 * b) % m ∨ (a + b) % m = (2 * w) % m)
def breakerSteps (H : List (List Nat)) : List Nat → List (List Nat)
  | [] => H | v :: vs => breakerSteps (H.filter (fun e => !(e.elem v))) vs
def makerStep (H : List (List Nat)) (x : Nat) : List (List Nat) := H.map (fun e => e.filter (· != x))
inductive BreakerWinsBiased (q : Nat) : List Nat → List (List Nat) → Bool → Prop where
  | empty_board (H : List (List Nat)) (turn : Bool) (hwin : ∀ e, e ∈ H → e ≠ []) :
      BreakerWinsBiased q [] H turn
  | breaker_move (board : List Nat) (H : List (List Nat)) (ys rem : List Nat)
      (hwin : ∀ e, e ∈ H → e ≠ []) (hys_len : ys.length = min q board.length)
      (hrem_sub : ∀ x, x ∈ rem → x ∈ board) (hrem_len : rem.length + ys.length = board.length)
      (hnext : BreakerWinsBiased q rem (breakerSteps H ys) false) :
      BreakerWinsBiased q board H true
  | maker_move (board : List Nat) (H : List (List Nat)) (hwin : ∀ e, e ∈ H → e ≠ [])
      (hnext : ∀ x, x ∈ board → BreakerWinsBiased q (board.filter (· != x)) (makerStep H x) true) :
      BreakerWinsBiased q board H false
def allKAPs (N k : Nat) : List (List Nat) :=
  (List.range N).flatMap (fun d0 => let d := d0 + 1
    let cnt := if (k - 1) * d < N then N - (k - 1) * d else 0
    (List.range cnt).map (fun a => (List.range k).map (fun i => a + i * d)))

/-! ## Private Functorial Bridges to `TenFrontiers.*` -/

private theorem sumNat_eq_di (n : Nat) (f : Nat → Nat) :
    sumNat n f = TenFrontiers.DensityIncrement.sumNat n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, TenFrontiers.DensityIncrement.sumNat, ih]

private theorem sumNat_eq_er (n : Nat) (f : Nat → Nat) :
    sumNat n f = TenFrontiers.ElsholtzRoth.sumRangeNat n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, TenFrontiers.ElsholtzRoth.sumRangeNat, ih]

private theorem countRangeBool_eq_er (n : Nat) (p : Nat → Bool) :
    countRangeBool n p = TenFrontiers.ElsholtzRoth.countRangeBool n p := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [countRangeBool, TenFrontiers.ElsholtzRoth.countRangeBool, ih]

private theorem cardOn_eq_di (N : Nat) (A : Nat → Bool) :
    cardOn N A = TenFrontiers.DensityIncrement.cardOn N A :=
  sumNat_eq_di N _

private theorem count3APs_eq_di (N : Nat) (A : Nat → Bool) :
    count3APs N A = TenFrontiers.DensityIncrement.count3APs N A := by
  unfold count3APs TenFrontiers.DensityIncrement.count3APs
  rw [sumNat_eq_di]
  apply TenFrontiers.DensityIncrement.sumNat_congr
  intro d0 _
  exact sumNat_eq_di N _

private theorem intSum_eq_rs (d : Nat) (f : Nat → Int) :
    intSum d f = TenFrontiers.RankinAndSlice.intSum d f := by
  induction d with
  | zero => rfl
  | succ k ih => simp only [intSum, TenFrontiers.RankinAndSlice.intSum, ih]

private theorem countBelow_eq_cc (M : Nat) (p : Nat → Bool) :
    countBelow M p = TenFrontiers.CountingContainers.countBelow M p := by
  induction M with
  | zero => rfl
  | succ k ih => simp only [countBelow, TenFrontiers.CountingContainers.countBelow, ih]

private theorem mvPow_eq_cs (M : Mat2) (N : TenFrontiers.CapSetTransfer.Mat2)
    (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) :
    ∀ k v, mvPow M k v = TenFrontiers.CapSetTransfer.mvPow N k v
  | 0, _ => rfl
  | k + 1, v => by
    simp only [mvPow, TenFrontiers.CapSetTransfer.mvPow, mv2, TenFrontiers.CapSetTransfer.mv2,
      mvPow_eq_cs M N ha hb hc hd k v, ha, hb, hc, hd]

private def toCoreFieldOps {F : Type} [DecidableEq F] (K : FieldOps F) :
    TenFrontiers.RankinAndSlice.FieldOps F :=
  ⟨K.zero, K.one, K.add, K.neg, K.mul, K.inv, K.one_ne_zero, K.add_assoc, K.add_comm,
   K.zero_add, K.add_neg_cancel, K.mul_assoc, K.mul_comm, K.one_mul, K.left_distrib, K.mul_inv_cancel⟩

private def toCoreFinAbGroup {G : Type} [DecidableEq G] (A : FinAbGroup G) :
    TenFrontiers.RankinAndSlice.FinAbGroup G :=
  ⟨A.elems, A.nodup, A.complete, A.zero, A.add, A.neg, A.add_assoc, A.add_comm, A.zero_add, A.add_neg_cancel⟩

private def toCoreFourSlice {G F : Type} : FourSlice G F → TenFrontiers.RankinAndSlice.FourSlice G F
  | .dir0 f H => .dir0 f H
  | .dir1 f H => .dir1 f H
  | .dir2 f H => .dir2 f H
  | .dir3 f H => .dir3 f H

private theorem fsum_map_slice {G F : Type} [DecidableEq F] (K : FieldOps F)
    (slices : List (FourSlice G F)) (x₁ x₂ x₃ x₄ : G) :
    fsum K slices (fun s => evalSlice K s x₁ x₂ x₃ x₄) =
    (toCoreFieldOps K).fsum (slices.map toCoreFourSlice)
      (fun s => TenFrontiers.RankinAndSlice.evalSlice (toCoreFieldOps K) s x₁ x₂ x₃ x₄) := by
  induction slices with
  | nil => rfl
  | cons s ss ih =>
    simp only [fsum, List.map, TenFrontiers.RankinAndSlice.FieldOps.fsum, ih]
    cases s <;> rfl

private def toCoreGroupOps {G : Type} (gr : GroupOps G) : TenFrontiers.Sabatini.GroupOps G :=
  ⟨gr.one, gr.mul, gr.inv, gr.mul_assoc, gr.one_mul, gr.mul_one, gr.inv_mul_cancel, gr.mul_inv_cancel⟩

private def ofCoreGroupOps {G : Type} (gr : TenFrontiers.Sabatini.GroupOps G) : GroupOps G :=
  ⟨gr.one, gr.mul, gr.inv, gr.mul_assoc, gr.one_mul, gr.mul_one, gr.inv_mul_cancel, gr.mul_inv_cancel⟩

private theorem gPow_eq_core {G : Type} (gr : GroupOps G) (x : G) :
    ∀ n, gPow gr x n = (toCoreGroupOps gr).pow x n
  | 0 => rfl
  | n + 1 => by simp only [gPow, TenFrontiers.Sabatini.GroupOps.pow, toCoreGroupOps, gPow_eq_core gr x n]

private theorem gPow_ofCore {G : Type} (gr : TenFrontiers.Sabatini.GroupOps G) (x : G) :
    ∀ n, gPow (ofCoreGroupOps gr) x n = gr.pow x n
  | 0 => rfl
  | n + 1 => by
    unfold gPow TenFrontiers.Sabatini.GroupOps.pow
    rw [gPow_ofCore gr x n]
    rfl

private theorem breakerSteps_eq_bg (H : List (List Nat)) (ys : List Nat) :
    breakerSteps H ys = TenFrontiers.BiasedMakerBreaker.breakerSteps H ys := by
  induction ys generalizing H with
  | nil => rfl
  | cons v vs ih => exact ih _

private theorem ofCoreBreakerWins {q : Nat} {board : List Nat} {H : List (List Nat)} {turn : Bool}
    (h : TenFrontiers.BiasedMakerBreaker.BreakerWinsBiased q board H turn) :
    BreakerWinsBiased q board H turn := by
  induction h with
  | empty_board H turn hwin => exact .empty_board H turn hwin
  | breaker_move board H ys rem hwin hys hrem_sub hrem_len _ ih =>
    exact .breaker_move board H ys rem hwin hys hrem_sub hrem_len (breakerSteps_eq_bg H ys ▸ ih)
  | maker_move board H hwin _ ih =>
    exact .maker_move board H hwin ih

/-! ## The 13 Palomar Challenge Theorems (All 10 Frontiers — Proved!) -/

theorem fourier_free_l2_density_increment (q Δ : Nat) (hq : 1 ≤ q) (c : Nat → Nat)
    (hEnergy : sumNat q c * sumNat q c + Δ ≤ q * sumNat q (fun r => c r * c r)) :
    ∃ r0 : Nat, r0 < q ∧ sumNat q c * sumNat q c + Δ ≤ q * sumNat q c * c r0 := by
  rw [sumNat_eq_di, sumNat_eq_di] at hEnergy
  rw [sumNat_eq_di]
  exact TenFrontiers.DensityIncrement.fourier_free_l2_density_increment q Δ hq c hEnergy

theorem varnavides_density_3_5_quadratic (N : Nat) (A : Nat → Bool)
    (hdense : 3 * N ≤ 5 * cardOn N A) :
    let Q := N / 300; 4 * (Q * N) ≤ 2560 * count3APs N A + 560 * (Q * Q) := by
  rw [cardOn_eq_di] at hdense
  rw [count3APs_eq_di]
  exact TenFrontiers.DensityIncrement.varnavides_density_3_5_quadratic N A hdense

theorem elsholtz_roth_thm_3_5_block_induction {α : Type} {Q β : Nat} (hQ : 1 ≤ Q) (hβ : β ≤ Q)
    {add : α → α → α} {B : α → Nat → Prop} {F : α → Prop}
    (hB : IsBlock Q add B) (hF : NonMidpointReducible add F) :
    IsBlock Q (prodAdd Q add) (BPlus Q B F β) := by
  have hcore := TenFrontiers.ElsholtzRoth.elsholtz_roth_thm_3_5_block_induction hQ hβ
    ⟨hB.level_lt, hB.no_wrap, hB.slices_red⟩ hF
  exact ⟨hcore.level_lt, hcore.no_wrap, hcore.slices_red⟩

theorem elsholtz_roth_T3_beats_EHPS_and_555tery :
    NonMidpointReducible (prodAdd 10 (prodAdd 10 (addMod 10))) (fun p => T3Block 10 5 16 p.1 p.2) ∧
    sumNat 40 (fun w => sumNat 40 (fun s => countRangeBool 40 (fun u => inT3Bool 10 5 16 u s w))) = 10522 ∧
    10522 ^ 2 * 24 ^ 3 > 7 ^ 3 * 64000 ^ 2 ∧ 10522 ^ 2 * 250 ^ 3 > 73 ^ 3 * 64000 ^ 2 := by
  have h := TenFrontiers.ElsholtzRoth.elsholtz_roth_T3_beats_EHPS_and_555tery
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2⟩
  have hsum : sumNat 40 (fun w => sumNat 40 (fun s => countRangeBool 40 (fun u => inT3Bool 10 5 16 u s w))) =
      TenFrontiers.ElsholtzRoth.sumRangeNat 40 (fun w =>
        TenFrontiers.ElsholtzRoth.sumRangeNat 40 (fun s =>
          TenFrontiers.ElsholtzRoth.countRangeBool 40 (fun u => TenFrontiers.ElsholtzRoth.inT3Bool 10 5 16 u s w))) := by
    rw [sumNat_eq_er]
    have hc : ∀ w, sumNat 40 (fun s => countRangeBool 40 (fun u => inT3Bool 10 5 16 u s w)) =
        TenFrontiers.ElsholtzRoth.sumRangeNat 40 (fun s =>
          TenFrontiers.ElsholtzRoth.countRangeBool 40 (fun u => TenFrontiers.ElsholtzRoth.inT3Bool 10 5 16 u s w)) := by
      intro w
      rw [sumNat_eq_er]
      have hsub : ∀ s, countRangeBool 40 (fun u => inT3Bool 10 5 16 u s w) =
          TenFrontiers.ElsholtzRoth.countRangeBool 40 (fun u => TenFrontiers.ElsholtzRoth.inT3Bool 10 5 16 u s w) := by
        intro s
        rw [countRangeBool_eq_er]
        rfl
      simp only [hsub]
    simp only [hc]
  rw [hsum]
  exact h.2.1

theorem karingula_lovett_thm_3_k4_maximal_slice_rank {G F : Type} [DecidableEq G] [DecidableEq F]
    (A : FinAbGroup G) (K : FieldOps F) (S : G → G → G → G → F)
    (hFaithful : IsFaithful4APTensor A K S) {R : Nat} (hSR : HasSliceRankAtMost K S R) :
    A.elems.length ≤ R := by
  rcases hSR with ⟨slices, hlen, hrep⟩
  have hSR' : TenFrontiers.RankinAndSlice.HasSliceRankAtMost (toCoreFieldOps K) S R :=
    ⟨slices.map toCoreFourSlice, by rw [List.length_map]; exact hlen,
     fun x₁ x₂ x₃ x₄ => by rw [hrep x₁ x₂ x₃ x₄, fsum_map_slice]⟩
  exact TenFrontiers.RankinAndSlice.karingula_lovett_thm_3_k4_maximal_slice_rank
    (toCoreFinAbGroup A) (toCoreFieldOps K) S hFaithful hSR'

theorem l2m_sphere_avoid_2m1_ap (d m : Nat) (hm : 1 ≤ m) (R : Int) (a v : Nat → Int)
    (hon : ∀ t : Nat, t ≤ 2 * m → intSum d (fun i => (a i + v i * (t : Int)) ^ (2 * m)) = R) :
    ∀ i, i < d → v i = 0 := by
  exact TenFrontiers.RankinAndSlice.l2m_sphere_avoid_2m1_ap d m hm R a v
    (fun t ht => by rw [← intSum_eq_rs]; exact hon t ht)

theorem exact_block12_container_I3_all_N (N : Nat) :
    countKAPFree N 3 ≤ 705 ^ (N / 12) * 2 ^ (N % 12) ∧ 705 < 7 ^ 4 := by
  unfold countKAPFree
  rw [countBelow_eq_cc]
  exact TenFrontiers.CountingContainers.exact_block12_container_I3_all_N N

theorem lu_2026_round9_spectral_dominance :
    (∃ v : Nat × Nat, 0 < v.1 ∧ 0 < v.2 ∧ ∀ k : Nat, luJ ^ k * v.1 ≤ (mvPow luP0 k v).1 ∧ luJ ^ k * v.2 ≤ (mvPow luP0 k v).2) ∧
    (∃ z₁ : Nat × Nat, 0 < z₁.1 ∧ 0 < z₁.2 ∧ ∀ k : Nat, 1 ≤ k → (mvPow luP1 k z₁).1 < luJ ^ k * z₁.1 ∧ (mvPow luP1 k z₁).2 < luJ ^ k * z₁.2) ∧
    (∃ z₂ : Nat × Nat, 0 < z₂.1 ∧ 0 < z₂.2 ∧ ∀ k : Nat, 1 ≤ k → (mvPow luP2 k z₂).1 < luJ ^ k * z₂.1 ∧ (mvPow luP2 k z₂).2 < luJ ^ k * z₂.2) ∧
    luS * luNum ^ 1000 < luJ * luDen ^ 1000 := by
  have h := TenFrontiers.CapSetTransfer.lu_2026_round9_spectral_dominance
  have hS : luS = TenFrontiers.CapSetTransfer.luS := rfl
  have hJ : luJ = TenFrontiers.CapSetTransfer.luJ := rfl
  have hN : luNum = TenFrontiers.CapSetTransfer.luNum := rfl
  have hD : luDen = TenFrontiers.CapSetTransfer.luDen := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases h.1 with ⟨v, h1, h2, hk⟩
    exact ⟨v, h1, h2, fun k => by rw [hJ, mvPow_eq_cs luP0 TenFrontiers.CapSetTransfer.luP0 rfl rfl rfl rfl]; exact hk k⟩
  · rcases h.2.1 with ⟨z, h1, h2, hk⟩
    exact ⟨z, h1, h2, fun k h1k => by rw [hJ, mvPow_eq_cs luP1 TenFrontiers.CapSetTransfer.luP1 rfl rfl rfl rfl]; exact hk k h1k⟩
  · rcases h.2.2.1 with ⟨z, h1, h2, hk⟩
    exact ⟨z, h1, h2, fun k h1k => by rw [hJ, mvPow_eq_cs luP2 TenFrontiers.CapSetTransfer.luP2 rfl rfl rfl rfl]; exact hk k h1k⟩
  · rw [hS, hJ, hN, hD]
    exact h.2.2.2

theorem sabatini_lemma_2_1_subgroup_density {G : Type} [DecidableEq G] (gr : FinGroup G) (k rH : Nat)
    (H A : List G) (hH_nd : H.Nodup) (hA_nd : A.Nodup) (hA_free : IsKAPFreeGrp gr.toGroupOps k (fun x => x ∈ A))
    (hH_bound : ∀ B : List G, B.Nodup → (∀ x, x ∈ B → x ∈ H) → IsKAPFreeGrp gr.toGroupOps k (fun x => x ∈ B) → B.length ≤ rH) :
    A.length * H.length ≤ rH * gr.elems.length := by
  let gr' : TenFrontiers.Sabatini.FinGroup G := ⟨toCoreGroupOps gr.toGroupOps, gr.elems, gr.nodup, gr.complete⟩
  have hiff : ∀ S : G → Prop, IsKAPFreeGrp gr.toGroupOps k S ↔ gr'.toGroupOps.IsKAPFree k S := by
    intro S
    unfold IsKAPFreeGrp TenFrontiers.Sabatini.GroupOps.IsKAPFree TenFrontiers.Sabatini.GroupOps.HasDistinctKProg
    constructor <;> (intro h ⟨a, d, h1, h2⟩; apply h; refine ⟨a, d, ?_, ?_⟩)
    · intro i hi; rw [gPow_eq_core]; exact h1 i hi
    · intro i j hi hj hij; rw [gPow_eq_core, gPow_eq_core]; exact h2 i j hi hj hij
    · intro i hi; rw [← gPow_eq_core]; exact h1 i hi
    · intro i j hi hj hij; rw [← gPow_eq_core, ← gPow_eq_core]; exact h2 i j hi hj hij
  exact TenFrontiers.Sabatini.sabatini_lemma_2_1_subgroup_density gr' k rH H A hH_nd hA_nd
    ((hiff _).mp hA_free) (fun B hBnd hBsub hBfree => hH_bound B hBnd hBsub ((hiff _).mpr hBfree))

theorem sabatini_class2_baer_abelian_transfer {H : Type} (G : Class2Group H) :
    ∃ (Ab : Type) (grp : GroupOps Ab) (φ : Ab → H),
      (∀ x y, grp.mul x y = grp.mul y x) ∧ (∀ a b, φ a = φ b → a = b) ∧
      (∀ x : H, (∃ u z : H, (∀ y : H, G.mul z y = G.mul y z) ∧ G.mul (G.mul u u) z = x) ↔ ∃ a : Ab, φ a = x) ∧
      (∀ k : Nat, ∀ S : Ab → Prop, IsKAPFreeGrp grp k S ↔ IsKAPFreeGrp G.toGroupOps k (fun y => ∃ a : Ab, φ a = y ∧ S a)) := by
  let G' : TenFrontiers.Sabatini.Class2Group H := ⟨toCoreGroupOps G.toGroupOps, G.comm_central⟩
  refine ⟨G'.H0, ofCoreGroupOps G'.baerAbelianGroup, G'.eval, G'.oplus_comm, fun a b => G'.eval_inj, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨u, z, hz, rfl⟩
      exact ⟨Quotient.mk G'.h0Setoid ⟨u, z, hz⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      refine Quotient.inductionOn a (fun r => ?_)
      exact ⟨r.u, r.z, r.hz, rfl⟩
  · intro k S
    have hcore := G'.sabatini_baer_k_ap_free_iff k S
    have hL : IsKAPFreeGrp (ofCoreGroupOps G'.baerAbelianGroup) k S ↔ G'.baerAbelianGroup.IsKAPFree k S := by
      unfold IsKAPFreeGrp TenFrontiers.Sabatini.GroupOps.IsKAPFree TenFrontiers.Sabatini.GroupOps.HasDistinctKProg
      constructor <;> (intro h ⟨a, d, h1, h2⟩; apply h; refine ⟨a, d, ?_, ?_⟩)
      · intro i hi; rw [gPow_ofCore]; exact h1 i hi
      · intro i j hi hj hij; rw [gPow_ofCore, gPow_ofCore]; exact h2 i j hi hj hij
      · intro i hi; rw [← gPow_ofCore]; exact h1 i hi
      · intro i j hi hj hij; rw [← gPow_ofCore, ← gPow_ofCore]; exact h2 i j hi hj hij
    have hR : IsKAPFreeGrp G.toGroupOps k (fun y => ∃ a : G'.H0, G'.eval a = y ∧ S a) ↔
        G'.toGroupOps.IsKAPFree k (fun y => ∃ a : G'.H0, G'.eval a = y ∧ S a) := by
      unfold IsKAPFreeGrp TenFrontiers.Sabatini.GroupOps.IsKAPFree TenFrontiers.Sabatini.GroupOps.HasDistinctKProg
      constructor <;> (intro h ⟨a, d, h1, h2⟩; apply h; refine ⟨a, d, ?_, ?_⟩)
      · intro i hi; rw [gPow_eq_core]; exact h1 i hi
      · intro i j hi hj hij; rw [gPow_eq_core, gPow_eq_core]; exact h2 i j hi hj hij
      · intro i hi; rw [← gPow_eq_core]; exact h1 i hi
      · intro i j hi hj hij; rw [← gPow_eq_core, ← gPow_eq_core]; exact h2 i j hi hj hij
    exact hL.trans (hcore.symm.trans hR.symm)

theorem exact_r3_50_51_and_plateau :
    IsExactR3 50 16 ∧ IsExactR3 51 17 ∧ ∀ N : Nat, 41 ≤ N → N ≤ 50 → IsExactR3 N 16 :=
  ⟨TenFrontiers.ExactR3.exact_r3_50,
   TenFrontiers.ExactR3.exact_r3_51,
   TenFrontiers.ExactR3.exact_r3_plateau_41_50⟩

theorem csajbok_nagy_thm_1_2_all_m (m : Nat) (hm : 1 ≤ m) :
    ∃ A : List Nat, Complete3APFreeZm m A ∧ A.length ^ 2 < 4 * m :=
  TenFrontiers.CsajbokNagy.csajbok_nagy_thm_1_2_all_m m hm

theorem biased_kap_maker_first_breaker_wins (N k q : Nat) (hk : 3 ≤ k) (hq : 1 ≤ q)
    (hcond : N * (N - 1) < 2 * (k - 1) * (q + 1) ^ (k - 1)) :
    BreakerWinsBiased q (List.range N) (allKAPs N k) false :=
  ofCoreBreakerWins (TenFrontiers.BiasedMakerBreaker.biased_kap_maker_first_breaker_wins N k q hk hq hcond)

end TenFrontiers.Palomar
