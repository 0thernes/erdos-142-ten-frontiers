module
import NonVacuity
-- False: subgroup density inequality cannot be sharpened to strict inequality when A = H = G
theorem false_sabatini_strict :
    ∀ A : List Bool, A.Nodup → A.length * 2 < 2 * 2 := by
  intro A _
  exact absurd (show ([false, true] : List Bool).length * 2 < 4 by decide) (by decide)
