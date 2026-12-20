module
import TenFrontiers

-- The size-17 witness on 51 sites rules out an upper bound of 16.
theorem refuteF08 :
    ¬ (TenFrontiers.ExactR3.R3UpperBound 51 16) := by
  intro h
  obtain ⟨W, hw, hlen⟩ := TenFrontiers.ExactR3.exact_r3_51.2
  have hbound := h W hw
  omega

#print axioms refuteF08
