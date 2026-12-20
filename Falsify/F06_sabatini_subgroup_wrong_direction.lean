module
import NonVacuity

-- The full two-element list attains equality in this cardinality comparison.
theorem refuteF06 :
    ¬ (∀ A : List Bool, A.Nodup → A.length * 2 < 2 * 2) := by
  intro h
  exact (by decide : ¬ [false, true].length * 2 < 2 * 2) (h [false, true] (by decide))

#print axioms refuteF06
