module

public import OctalGame.Verified
public import OctalGame.Digits

@[expose] public section

/-! Not every finite octal game is ultimately periodic. Run `lake build` and
then `lake env lean --trust=0 Audit.lean`. The main theorems are in Verified.lean;
the theorem below is the version with digits. -/

namespace OctalGame

theorem digit_counterexample : DigitCounterexample := digits_of_check Direct.padding_verified

end OctalGame
