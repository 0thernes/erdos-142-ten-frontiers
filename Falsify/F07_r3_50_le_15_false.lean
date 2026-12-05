module
import TenFrontiers
-- False: r_3(50) = 16, so R3UpperBound 50 15 is strictly false (witness wit41_16 has size 16)
theorem false_r3_50_le_15 : TenFrontiers.ExactR3.R3UpperBound 50 15 := by
  intro A hA
  have h := TenFrontiers.ExactR3.exact_r3_50.1 A hA
  omega
