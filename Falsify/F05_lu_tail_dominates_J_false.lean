module
import TenFrontiers
-- False: tail matrix luP1 has spectral radius STRICTLY LESS than luJ
theorem false_luP1_exceeds_J :
    TenFrontiers.CapSetTransfer.luJ * 1 ≤ (TenFrontiers.CapSetTransfer.mvPow TenFrontiers.CapSetTransfer.luP1 1 (1, 1)).1 ∧
    TenFrontiers.CapSetTransfer.luJ * 1 ≤ (TenFrontiers.CapSetTransfer.mvPow TenFrontiers.CapSetTransfer.luP1 1 (1, 1)).2 := by
  decide
