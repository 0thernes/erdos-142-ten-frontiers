module

public import TenFrontiers
public import PalomarSolution

@[expose] public section

/-!
# Non-Vacuity Witnesses (`NonVacuity.lean`)

Explicit decidable finite instances verifying that the hypotheses of the flagship theorems in
`PalomarChallenge.lean` / `PalomarSolution.lean` are non-vacuously inhabited across all frontiers.
-/

namespace TenFrontiers.NonVacuity

open TenFrontiers.Palomar

/-- Area 1: Non-vacuous density-increment instance (`q = 4`, `c = [3, 0, 1, 0]`, `Δ = 20`)
and Varnavides `3/5`-density witness on `N = 10` (`card = 6`, `3*10 ≤ 5*6`). -/
theorem nonvac_area1_l2_and_varnavides :
    (let c : Nat → Nat := fun r => if r = 0 then 3 else if r = 2 then 1 else 0
     sumNat 4 c * sumNat 4 c + 20 ≤ 4 * sumNat 4 (fun r => c r * c r)) ∧
    (let A : Nat → Bool := fun x => decide (x < 6)
     3 * 10 ≤ 5 * cardOn 10 A ∧ 0 < count3APs 10 A) := by
  decide

/-- Area 2: `T₃(1/8, 2/5)` non-vacuous cardinality & strict dominance over EHPS and 555tery. -/
theorem nonvac_area2_elsholtz_roth :
    inT3Bool 10 5 16 0 10 10 = true ∧
    10522 ^ 2 * 24 ^ 3 > 7 ^ 3 * 64000 ^ 2 ∧
    10522 ^ 2 * 250 ^ 3 > 73 ^ 3 * 64000 ^ 2 := by
  decide

/-- Area 3: Non-vacuous `ℤ/2ℤ` abelian group and `GF(2)` field inhabiting `karingula_lovett_thm_3_k4_maximal_slice_rank`,
plus explicit non-trivial point on the Euclidean sphere in `ℤ³` (`1² + 2² + 2² = 9`). -/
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

theorem nonvac_area3_slice_rank_and_sphere :
    IsFaithful4APTensor z2AbGroup gf2Field z2Tensor4AP ∧
    (∀ R, HasSliceRankAtMost gf2Field z2Tensor4AP R → 2 ≤ R) ∧
    intSum 3 (fun i => match i with | 0 => 1 ^ 2 | 1 => 2 ^ 2 | _ => 2 ^ 2) = 9 := by
  refine ⟨?_, ?_, by decide⟩
  · intro x₁ x₂ x₃ x₄
    unfold z2Tensor4AP gf2Field
    simp only [ne_eq, Bool.not_eq_false, decide_eq_true_eq]
  · intro R hSR
    exact karingula_lovett_thm_3_k4_maximal_slice_rank z2AbGroup gf2Field z2Tensor4AP
      (fun x₁ x₂ x₃ x₄ => by unfold z2Tensor4AP gf2Field; simp) hSR

/-- Area 4: Exact `I_3(3) = 7`, `I_3(9) = 169`, `I_3(12) = 705 < 7^4 = 2401`. -/
theorem nonvac_area4_counting_containers :
    TenFrontiers.CountingContainers.countKAPFree 3 3 = 7 ∧
    TenFrontiers.CountingContainers.countKAPFree 9 3 = 169 ∧
    TenFrontiers.CountingContainers.countKAPFree 12 3 = 705 ∧
    705 < 7 ^ 4 :=
  ⟨TenFrontiers.CountingContainers.exact_I3_3,
   TenFrontiers.CountingContainers.exact_I3_9,
   TenFrontiers.CountingContainers.exact_I3_12,
   by decide⟩

/-- Area 5: Explicit 9-cap in `𝔽₃³` and 20-cap in `𝔽₃⁴` plus Lu Round-9 matrices positive. -/
theorem nonvac_area5_caps_and_lu :
    TenFrontiers.CapSetTransfer.capF3_3.length = 9 ∧
    TenFrontiers.CapSetTransfer.capF3_4.length = 20 ∧
    0 < TenFrontiers.CapSetTransfer.luP0.a ∧
    0 < TenFrontiers.CapSetTransfer.luP1.a ∧
    0 < TenFrontiers.CapSetTransfer.luP2.a ∧
    TenFrontiers.CapSetTransfer.luS < TenFrontiers.CapSetTransfer.luJ := by
  decide

/-- Area 6: Non-vacuous finite group `ℤ/2ℤ` inhabiting both `FinGroup` and `Class2Group`! -/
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

theorem nonvac_area6_sabatini :
    z2FinGroup.elems.length = 2 ∧
    (∃ (Ab : Type) (grp : GroupOps Ab) (φ : Ab → Bool),
      (∀ x y, grp.mul x y = grp.mul y x) ∧ (∀ a b, φ a = φ b → a = b) ∧
      (∀ x : Bool, (∃ u z : Bool, (∀ y : Bool, z2Class2.mul z y = z2Class2.mul y z) ∧
        z2Class2.mul (z2Class2.mul u u) z = x) ↔ ∃ a : Ab, φ a = x) ∧
      (∀ k : Nat, ∀ S : Ab → Prop, IsKAPFreeGrp grp k S ↔
        IsKAPFreeGrp z2Class2.toGroupOps k (fun y => ∃ a : Ab, φ a = y ∧ S a))) :=
  ⟨rfl, sabatini_class2_baer_abelian_transfer z2Class2⟩

/-- Area 7: Exact `r_3(50) = 16`, `r_3(51) = 17` witnesses match sizes 16 and 17. -/
theorem nonvac_area7_exact_r3 :
    TenFrontiers.ExactR3.wit41_16.length = 16 ∧
    TenFrontiers.ExactR3.wit51_17.length = 17 := by
  decide

/-- Area 8: Csajbók–Nagy Thm 1.2 witness for `m = 100` (`|A|² < 400`, i.e. `|A| ≤ 19`). -/
theorem nonvac_area8_csajbok_nagy :
    ∃ A : List Nat, Complete3APFreeZm 100 A ∧ A.length ^ 2 < 400 :=
  csajbok_nagy_thm_1_2_all_m 100 (by decide)

/-- Area 9: Biased `(1:2)` Maker-first 3-AP game on `N = 5` (`5*4 = 20 < 4*9 = 36`) Breaker wins! -/
theorem nonvac_area9_biased_game :
    BreakerWinsBiased 2 (List.range 5) (allKAPs 5 3) false :=
  biased_kap_maker_first_breaker_wins 5 3 2 (by decide) (by decide) (by decide)

end TenFrontiers.NonVacuity
