module
import TenFrontiers

-- The size-16 witness on 50 sites rules out an upper bound of 15.
theorem refuteF07 :
    ¬ (TenFrontiers.ExactR3.R3UpperBound 50 15) := by
  intro h
  obtain ⟨W, hw, hlen⟩ := TenFrontiers.ExactR3.exact_r3_50.2
  have hbound := h W hw
  omega

#print axioms refuteF07
