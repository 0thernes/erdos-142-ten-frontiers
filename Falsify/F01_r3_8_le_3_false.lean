module
import TenFrontiers
-- False: r_3(8) = 4, not <= 3 (witness {0,1,3,4} has size 4)
theorem false_r3_8_le_3 : TenFrontiers.ExactR3.R3UpperBound 8 3 := by
  have h := TenFrontiers.DensityIncrement.isR3Bound_8_4
  decide
