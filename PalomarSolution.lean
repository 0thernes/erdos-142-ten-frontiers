module

import TenFrontiers.SabatiniBaerTransfer
import TenFrontiers.CsajbokNagySaturation
import TenFrontiers.RankinSphereAndSliceObstruction
import TenFrontiers.ElsholtzRothTower

@[expose] public section

/-!
# Palomar Solution Surface — Four 2026 Additive Combinatorics Frontier Formalizations (Zero-Mathlib Lean 4.35.0)
Zero-`sorry` proofs of all 6 theorems specified in `PalomarChallenge.lean`.
-/

namespace TenFrontiers.Palomar

/-! ### 1. Sabatini (2026): Non-Abelian `k`-APs & Class-2 Nilpotent Baer Transfer -/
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

/-! ### 2. Csajbók & Nagy (2026): Complete 3-AP-Free Subsets of `ℤ/mℤ` -/
def Complete3APFreeZm (m : Nat) (A : List Nat) : Prop :=
  (A.Nodup ∧ (∀ x, x ∈ A → x < m) ∧
    ∀ x, x ∈ A → ∀ y, y ∈ A → ∀ z, z ∈ A → x ≠ y → y ≠ z → x ≠ z → (x + z) % m ≠ (2 * y) % m) ∧
  ∀ w, w < m → w ∉ A →
    ∃ a, a ∈ A ∧ ∃ b, b ∈ A ∧ a ≠ b ∧ ((a + w) % m = (2 * b) % m ∨ (a + b) % m = (2 * w) % m)

/-! ### 3. Karingula & Lovett (2026): 4-AP Tensor Slice Rank Over Every Field -/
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

/-! ### 4. Elsholtz & Roth (2026): Discrete Block Induction & 3D Block `T₃(1/8, 2/5)` -/
def sumNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with | 0 => 0 | k + 1 => sumNat k f + f k
def countRangeBool (n : Nat) (p : Nat → Bool) : Nat :=
  match n with | 0 => 0 | k + 1 => countRangeBool k p + if p k then 1 else 0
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

/-! ## Private Functorial Bridges -/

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

private theorem fsum_zero_of_all {F α : Type} [DecidableEq F] (K : FieldOps F)
    (l : List α) (f : α → F) (h : ∀ x ∈ l, f x = K.zero) : fsum K l f = K.zero := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [fsum, h a (List.Mem.head xs), K.zero_add]
    exact ih (fun x hx => h x (List.Mem.tail a hx))

private theorem fsum_indicator_eq {G F : Type} [DecidableEq G] [DecidableEq F]
    (K : FieldOps F) (l : List G) (hnd : l.Nodup) (x : G) (hx : x ∈ l) (v : F) :
    fsum K l (fun g => K.mul (if x = g then K.one else K.zero) v) = v := by
  have hzero_mul : ∀ b : F, K.mul K.zero b = K.zero := fun b =>
    (toCoreFieldOps K).zero_mul b
  have hadd_zero : ∀ a : F, K.add a K.zero = a := fun a =>
    (toCoreFieldOps K).add_zero a
  induction l with
  | nil => cases hx
  | cons a xs ih =>
    have ⟨ha_not, hxs_nd⟩ := List.nodup_cons.1 hnd
    simp only [fsum]
    cases hx with
    | head =>
      simp only [↓reduceIte, K.one_mul]
      have hrest : fsum K xs (fun g => K.mul (if x = g then K.one else K.zero) v) = K.zero :=
        fsum_zero_of_all K xs _ (fun g hg => by
          have hne : x ≠ g := fun h => ha_not (h ▸ hg)
          simp only [hne, ↓reduceIte]
          exact hzero_mul v)
      rw [hrest, hadd_zero]
    | tail _ htl =>
      have hne : x ≠ a := fun h => ha_not (h ▸ htl)
      simp only [hne, ↓reduceIte, hzero_mul, K.zero_add]
      exact ih hxs_nd htl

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

/-! ## The 6 Palomar Challenge Theorems (Proved!) -/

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
      ((∃ e : Ab, φ e = G.one) ∧ (∀ a b : Ab, ∃ c : Ab, φ c = G.mul (φ a) (φ b)) ∧ (∀ a : Ab, ∃ b : Ab, φ b = G.inv (φ a))) ∧
      (∀ k : Nat, ∀ S : Ab → Prop, IsKAPFreeGrp grp k S ↔ IsKAPFreeGrp G.toGroupOps k (fun y => ∃ a : Ab, φ a = y ∧ S a)) := by
  let G' : TenFrontiers.Sabatini.Class2Group H := ⟨toCoreGroupOps G.toGroupOps, G.comm_central⟩
  refine ⟨G'.H0, ofCoreGroupOps G'.baerAbelianGroup, G'.eval, G'.oplus_comm, fun a b => G'.eval_inj, ?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨u, z, hz, rfl⟩
      exact ⟨Quotient.mk G'.h0Setoid ⟨u, z, hz⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      refine Quotient.inductionOn a (fun r => ?_)
      exact ⟨r.u, r.z, r.hz, rfl⟩
  · refine ⟨⟨G'.zeroH0, G'.eval_zeroH0⟩, ?_, ?_⟩
    · intro a b
      -- φ(a ⊕ b) * β(a,b) = φ(a) * φ(b), and β(a,b) ∈ Z(H) lies in H0!
      have hev := G'.eval_oplus a b
      have hbc := G'.beta_isCentral a b
      refine ⟨G'.oplus (G'.oplus a b) (G'.centralToH0 (G'.beta a b) hbc), ?_⟩
      rw [G'.eval_oplus, G'.eval_centralToH0, G'.beta_central_right _ _ hbc,
          G'.toGroupOps.inv_one, G'.mul_one, hev, G'.mul_assoc,
          G'.inv_mul_cancel, G'.mul_one]
      rfl
    · intro a
      exact ⟨G'.negH0 a, G'.eval_negH0 a⟩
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

theorem csajbok_nagy_thm_1_2_all_m (m : Nat) (hm : 1 ≤ m) :
    ∃ A : List Nat, Complete3APFreeZm m A ∧ A.length ^ 2 < 4 * m :=
  TenFrontiers.CsajbokNagy.csajbok_nagy_thm_1_2_all_m m hm

theorem karingula_lovett_thm_3_k4_maximal_slice_rank {G F : Type} [DecidableEq G] [DecidableEq F]
    (A : FinAbGroup G) (K : FieldOps F) (S : G → G → G → G → F)
    (hFaithful : IsFaithful4APTensor A K S) :
    HasSliceRankAtMost K S A.elems.length ∧
    ∀ R : Nat, HasSliceRankAtMost K S R → A.elems.length ≤ R := by
  constructor
  · -- Upper bound sr(S) ≤ |G| via indicator slices along coordinate 1
    let slices : List (FourSlice G F) :=
      A.elems.map (fun g => FourSlice.dir0 (fun x₁ => if x₁ = g then K.one else K.zero)
        (fun x₂ x₃ x₄ => S g x₂ x₃ x₄))
    refine ⟨slices, by simp [slices], fun x₁ x₂ x₃ x₄ => ?_⟩
    have hmap : fsum K slices (fun s => evalSlice K s x₁ x₂ x₃ x₄) =
        fsum K A.elems (fun g => K.mul (if x₁ = g then K.one else K.zero) (S g x₂ x₃ x₄)) := by
      dsimp only [slices]
      generalize A.elems = L
      induction L with
      | nil => rfl
      | cons g gs ih =>
        simp only [List.map, fsum, ih]
        rfl
    rw [hmap]
    -- Replace `S g` by `S x₁` using the indicator `x₁ = g`
    have hcongr : ∀ L : List G,
        fsum K L (fun g => K.mul (if x₁ = g then K.one else K.zero) (S g x₂ x₃ x₄)) =
        fsum K L (fun g => K.mul (if x₁ = g then K.one else K.zero) (S x₁ x₂ x₃ x₄)) := by
      have hzm : ∀ b : F, K.mul K.zero b = K.zero := fun b => (toCoreFieldOps K).zero_mul b
      intro L
      induction L with
      | nil => rfl
      | cons g gs ih =>
        simp only [fsum, ih]
        by_cases h : x₁ = g
        · subst h; rfl
        · simp only [h, ↓reduceIte, hzm]
    rw [hcongr A.elems, fsum_indicator_eq K A.elems A.nodup x₁ (A.complete x₁)]
  · intro R hSR
    rcases hSR with ⟨slices, hlen, hrep⟩
    have hSR' : TenFrontiers.RankinAndSlice.HasSliceRankAtMost (toCoreFieldOps K) S R :=
      ⟨slices.map toCoreFourSlice, by rw [List.length_map]; exact hlen,
       fun x₁ x₂ x₃ x₄ => by rw [hrep x₁ x₂ x₃ x₄, fsum_map_slice]⟩
    exact TenFrontiers.RankinAndSlice.karingula_lovett_thm_3_k4_maximal_slice_rank
      (toCoreFinAbGroup A) (toCoreFieldOps K) S hFaithful hSR'

theorem elsholtz_roth_thm_3_5_block_induction {α : Type} {Q β : Nat} (hQ : 1 ≤ Q) (hβ : β ≤ Q)
    {add : α → α → α} {B : α → Nat → Prop} {F : α → Prop}
    (hB : IsBlock Q add B) (hF : NonMidpointReducible add F) :
    IsBlock Q (prodAdd Q add) (BPlus Q B F β) := by
  have hcore := TenFrontiers.ElsholtzRoth.elsholtz_roth_thm_3_5_block_induction hQ hβ
    ⟨hB.level_lt, hB.no_wrap, hB.slices_red⟩ hF
  exact ⟨hcore.level_lt, hcore.no_wrap, hcore.slices_red⟩

theorem elsholtz_roth_T3_beats_EHPS_and_555tery :
    NonMidpointReducible (prodAdd 10 (prodAdd 10 (addMod 10))) (fun p => T3Block 10 5 16 p.1 p.2) ∧
    (∀ u s w : Nat, inT3Bool 10 5 16 u s w = true ↔ T3Block 10 5 16 (u, s) w) ∧
    sumNat 40 (fun w => sumNat 40 (fun s => countRangeBool 40 (fun u => inT3Bool 10 5 16 u s w))) = 10522 ∧
    10522 ^ 2 * 24 ^ 3 > 7 ^ 3 * 64000 ^ 2 ∧ 10522 ^ 2 * 250 ^ 3 > 73 ^ 3 * 64000 ^ 2 := by
  have h := TenFrontiers.ElsholtzRoth.elsholtz_roth_T3_beats_EHPS_and_555tery
  refine ⟨h.1, fun u s w => TenFrontiers.ElsholtzRoth.inT3Bool_iff 10 5 16 u s w, ?_, h.2.2.1, h.2.2.2⟩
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

end TenFrontiers.Palomar
