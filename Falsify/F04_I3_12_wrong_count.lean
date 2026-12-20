module
import TenFrontiers

-- The verified count of 705 rules out the one-point decrease.
theorem refuteF04 :
    ¬ (TenFrontiers.CountingContainers.countKAPFree 12 3 = 704) := by
  rw [TenFrontiers.CountingContainers.exact_I3_12]
  decide

#print axioms refuteF04
