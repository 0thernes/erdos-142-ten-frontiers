module
import TenFrontiers

-- The four points 0, 1, 3 and 4 refute the proposed upper bound of three.
theorem refuteF01 :
    ¬ (TenFrontiers.ExactR3.R3UpperBound 8 3) := by
  intro h
  have hw : TenFrontiers.ExactR3.Is3APFree 8 [0, 1, 3, 4] := by
    refine ⟨by decide, ?_, ?_⟩
    · intro x hx
      simp at hx
      omega
    · intro a d hd ha hb hc
      simp at ha hb hc
      omega
  exact (by decide : ¬ [0, 1, 3, 4].length ≤ 3) (h _ hw)

#print axioms refuteF01
