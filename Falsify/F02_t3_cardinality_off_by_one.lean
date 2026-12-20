module
import PalomarSolution

-- The verified count of 10522 rules out the one-point increase.
theorem refuteF02 :
    ¬ (TenFrontiers.Palomar.sumNat 40 (fun w =>
      TenFrontiers.Palomar.sumNat 40 (fun s =>
        TenFrontiers.Palomar.countRangeBool 40 (fun u =>
          TenFrontiers.Palomar.inT3Bool 10 5 16 u s w))) = 10523) := by
  rw [TenFrontiers.Palomar.elsholtz_roth_T3_beats_EHPS_and_555tery.2.2.1]
  decide

#print axioms refuteF02
