module
import NonVacuity

-- The faithful tensor over Z/2Z requires at least two slices.
theorem refuteF03 :
    ¬ (TenFrontiers.Palomar.HasSliceRankAtMost TenFrontiers.NonVacuity.gf2Field
      TenFrontiers.NonVacuity.z2Tensor4AP 1) := by
  intro h
  exact (by decide : ¬ 2 ≤ 1) (TenFrontiers.NonVacuity.nonvac_karingula_lovett.2.2 1 h)

#print axioms refuteF03
