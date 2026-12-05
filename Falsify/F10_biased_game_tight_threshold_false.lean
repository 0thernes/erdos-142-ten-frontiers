module
import PalomarSolution
-- False: N=6, k=3, q=1 has N*(N-1) = 30 >= 2*(3-1)*(1+1)^2 = 16, so hypothesis fails!
theorem false_biased_threshold :
    6 * (6 - 1) < 2 * (3 - 1) * (1 + 1) ^ (3 - 1) := by
  decide
