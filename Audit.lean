module

public import OctalGame

@[expose] public section

/-! Prints the main theorems and the axioms that they depend on. -/
#print OctalGame.DigitOptions
#print OctalGame.DigitCounterexample
#print OctalGame.AllFiniteOctalPeriodic
#print OctalGame.UltimatelyPeriodic
#check OctalGame.digit_counterexample
#check OctalGame.not_all_finite_octal_periodic
#check OctalGame.counterexample
#check OctalGame.Direct.detects_powers
#check OctalGame.Direct.zero_positions
#check OctalGame.Direct.identification_of_check
#check OctalGame.Direct.paddingCheck_iff

#print axioms OctalGame.Direct.nim_through_96P
#print axioms OctalGame.Direct.split_avoids
#print axioms OctalGame.Direct.split_hits
#print axioms OctalGame.Direct.paddingCheck_iff
#print axioms OctalGame.Direct.negative_of_check
#print axioms OctalGame.digits_of_check
#print axioms OctalGame.Direct.Certificate.covers_pairs
#print axioms OctalGame.Direct.Certificate.covers_exclusions
#print axioms OctalGame.Direct.Certificate.complete
#print axioms OctalGame.Direct.padding_verified
#print axioms OctalGame.Direct.nim_eq_proposed
#print axioms OctalGame.Direct.detects_powers
#print axioms OctalGame.counterexample
#print axioms OctalGame.not_all_finite_octal_periodic
#print axioms OctalGame.digit_counterexample
#print axioms OctalGame.Example12.output
#print axioms OctalGame.periodic_iff_window
