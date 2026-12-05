module
import PalomarSolution
-- False: tail matrix luP1 has spectral radius STRICTLY LESS than luJ
theorem false_luP1_exceeds_J :
    TenFrontiers.Palomar.luJ * 1 ≤ (TenFrontiers.Palomar.mvPow TenFrontiers.Palomar.luP1 1 (1, 1)).1 ∧
    TenFrontiers.Palomar.luJ * 1 ≤ (TenFrontiers.Palomar.mvPow TenFrontiers.Palomar.luP1 1 (1, 1)).2 := by
  decide
