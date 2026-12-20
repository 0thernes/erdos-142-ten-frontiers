module
import PalomarSolution

-- At modulus zero the proposed strict bound would require a negative square.
theorem refuteF09 :
    ¬ (∃ A : List Nat, TenFrontiers.Palomar.Complete3APFreeZm 0 A ∧ A.length ^ 2 < 0) := by
  rintro ⟨A, _, hlt⟩
  exact Nat.not_lt_zero _ hlt

#print axioms refuteF09
