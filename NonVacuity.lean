module

public import TenFrontiers
public import PalomarSolution

@[expose] public section

/-!
# Non-Vacuity Witnesses (`NonVacuity.lean`)

Explicit decidable finite instances verifying that the hypotheses of the compared theorems in
`PalomarChallenge.lean` / `PalomarSolution.lean` (and the companion modules in `TenFrontiers/`)
are non-vacuously inhabited.
-/

namespace TenFrontiers.NonVacuity

open TenFrontiers.Palomar

/-- Sabatini (2026): Non-vacuous finite group `ℤ/2ℤ` inhabiting both `FinGroup` and `Class2Group`. -/
def z2FinGroup : FinGroup Bool where
  one := false
  mul := xor
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
  mul_inv_cancel := by decide
  elems := [false, true]
  nodup := by decide
  complete := by intro x; cases x <;> decide

def z2Class2 : Class2Group Bool where
  one := false
  mul := xor
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
  mul_inv_cancel := by decide
  comm_central := by decide

theorem nonvac_sabatini :
    z2FinGroup.elems.length = 2 ∧
    (∃ (Ab : Type) (grp : GroupOps Ab) (φ : Ab → Bool),
      (∀ x y, grp.mul x y = grp.mul y x) ∧ (∀ a b, φ a = φ b → a = b) ∧
      (∀ x : Bool, (∃ u z : Bool, (∀ y : Bool, z2Class2.mul z y = z2Class2.mul y z) ∧
        z2Class2.mul (z2Class2.mul u u) z = x) ↔ ∃ a : Ab, φ a = x) ∧
      ((∃ e : Ab, φ e = z2Class2.one) ∧
        (∀ a b : Ab, ∃ c : Ab, φ c = z2Class2.mul (φ a) (φ b)) ∧
        (∀ a : Ab, ∃ b : Ab, φ b = z2Class2.inv (φ a))) ∧
      (∀ k : Nat, ∀ S : Ab → Prop, IsKAPFreeGrp grp k S ↔
        IsKAPFreeGrp z2Class2.toGroupOps k (fun y => ∃ a : Ab, φ a = y ∧ S a))) :=
  ⟨rfl, sabatini_class2_baer_abelian_transfer z2Class2⟩

/-- Csajbók–Nagy (2026): Witness for `m = 100` (`|A|² < 400`, i.e. `|A| ≤ 19`). -/
theorem nonvac_csajbok_nagy :
    ∃ A : List Nat, Complete3APFreeZm 100 A ∧ A.length ^ 2 < 400 :=
  csajbok_nagy_thm_1_2_all_m 100 (by decide)

/-- Karingula–Lovett (2026): Non-vacuous `ℤ/2ℤ` abelian group and `GF(2)` field with exact `sr = 2`. -/
def gf2Field : FieldOps Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  one_ne_zero := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg_cancel := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

def z2AbGroup : FinAbGroup Bool where
  elems := [false, true]
  nodup := by decide
  complete := by intro x; cases x <;> decide
  zero := false
  add := xor
  neg := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg_cancel := by decide

def z2Tensor4AP (x₁ x₂ x₃ x₄ : Bool) : Bool :=
  decide ((x₃, x₄) = phi4AP z2AbGroup (x₁, x₂))

theorem nonvac_karingula_lovett :
    IsFaithful4APTensor z2AbGroup gf2Field z2Tensor4AP ∧
    HasSliceRankAtMost gf2Field z2Tensor4AP 2 ∧
    (∀ R, HasSliceRankAtMost gf2Field z2Tensor4AP R → 2 ≤ R) := by
  have hf : IsFaithful4APTensor z2AbGroup gf2Field z2Tensor4AP := by
    intro x₁ x₂ x₃ x₄
    unfold z2Tensor4AP gf2Field
    simp only [ne_eq, Bool.not_eq_false, decide_eq_true_eq]
  have hkl := karingula_lovett_thm_3_k4_maximal_slice_rank z2AbGroup gf2Field z2Tensor4AP hf
  exact ⟨hf, hkl.1, hkl.2⟩

/-- Elsholtz–Roth (2026): Non-vacuous witness inside `T₃(1/8, 2/5)` and strict density inequalities. -/
theorem nonvac_elsholtz_roth :
    inT3Bool 10 5 16 0 10 10 = true ∧
    10522 ^ 2 * 24 ^ 3 > 7 ^ 3 * 64000 ^ 2 ∧
    10522 ^ 2 * 250 ^ 3 > 73 ^ 3 * 64000 ^ 2 := by
  decide

/-- Companion modules non-vacuity checks (outside `comparator.json`). -/
theorem nonvac_companions :
    TenFrontiers.CountingContainers.countKAPFree 12 3 = 705 ∧
    TenFrontiers.CapSetTransfer.capF3_3.length = 9 ∧
    TenFrontiers.CapSetTransfer.capF3_4.length = 20 ∧
    TenFrontiers.ExactR3.wit41_16.length = 16 ∧
    TenFrontiers.ExactR3.wit51_17.length = 17 :=
  ⟨TenFrontiers.CountingContainers.exact_I3_12, rfl, rfl, rfl, rfl⟩

end TenFrontiers.NonVacuity
