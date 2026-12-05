module
import NonVacuity
-- False: faithful 4-AP tensor over Z/2Z has slice rank >= 2, not <= 1
theorem false_slice_rank_1 :
    TenFrontiers.Palomar.HasSliceRankAtMost TenFrontiers.NonVacuity.gf2Field
      TenFrontiers.NonVacuity.z2Tensor4AP 1 := by
  decide
