module
import PalomarSolution
-- False: exact cardinality of T_3(1/8, 2/5) on (Z/40Z)^3 is 10522, not 10523
theorem false_t3_card :
    TenFrontiers.Palomar.sumNat 40 (fun w =>
      TenFrontiers.Palomar.sumNat 40 (fun s =>
        TenFrontiers.Palomar.countRangeBool 40 (fun u =>
          TenFrontiers.Palomar.inT3Bool 10 5 16 u s w))) = 10523 := by
  decide
