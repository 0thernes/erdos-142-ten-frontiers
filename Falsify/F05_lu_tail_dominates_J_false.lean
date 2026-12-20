module
import TenFrontiers

-- Test componentwise domination only at the vector (1, 1) after one step.
theorem refuteF05 :
    ¬ (TenFrontiers.CapSetTransfer.luJ * 1 ≤ (TenFrontiers.CapSetTransfer.mvPow TenFrontiers.CapSetTransfer.luP1 1 (1, 1)).1 ∧
    TenFrontiers.CapSetTransfer.luJ * 1 ≤ (TenFrontiers.CapSetTransfer.mvPow TenFrontiers.CapSetTransfer.luP1 1 (1, 1)).2) := by
  decide

#print axioms refuteF05
