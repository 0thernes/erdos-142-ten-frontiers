module
import TenFrontiers

-- For N = 6, k = 3 and q = 1 the proposed hypothesis reduces to 30 < 16.
theorem refuteF10 :
    ¬ (6 * (6 - 1) < 2 * (3 - 1) * (1 + 1) ^ (3 - 1)) := by
  decide

#print axioms refuteF10
