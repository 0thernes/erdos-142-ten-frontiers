module
import TenFrontiers
-- False: r_3(51) = 17, so R3UpperBound 51 16 is strictly false (witness wit51_17 has size 17)
theorem false_r3_51_le_16 : TenFrontiers.ExactR3.R3UpperBound 51 16 := by
  intro A hA
  have h := TenFrontiers.ExactR3.exact_r3_51.1 A hA
  omega
