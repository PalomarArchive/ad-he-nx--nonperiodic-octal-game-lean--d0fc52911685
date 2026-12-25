module

public import OctalGame.Code

@[expose] public section

/-! The 38 main removals of Lemma 2. The comparisons are computed by the kernel. -/

namespace OctalGame.Direct

def Main.exactMatch (a : Main) : Bool :=
  let d := a.shift
  match a.expected with
  | .single x =>
    d.j != 0 && decide (x ∈ small) && d.c == singleShift d.j x &&
    small.all fun y => d.c != singleShift d.j y || x == y
  | .pair x y =>
    d.j == 0 && decide (x ∈ small ∧ y ∈ small) && d.c == pairShift x y &&
    small.all fun u => small.all fun v =>
      d.c != pairShift u v || (x == u && y == v) || (x == v && y == u)

set_option maxHeartbeats 6000000 in
theorem main_check :
    mainMoves.all (fun a => a.shift.allowed && a.exactMatch) = true := by
  decide +kernel

theorem main_checked {a : Main} (ha : a ∈ mainMoves) :
    a.shift.allowed = true ∧ a.exactMatch = true :=
  (Bool.and_eq_true _ _).mp (List.all_eq_true.mp main_check a ha)

end OctalGame.Direct
