module

public import OctalGame.Counterexample

@[expose] public section

/-! Run with `lake exe replay`. The program repeats the computation of Lemma 2.
It is not a part of the proof. -/
open OctalGame.Direct

def main (args : List String) : IO Unit := do
  let mut sizes : Std.HashSet Nat := {}
  for k in mainSizes ++ auxSizes do
    sizes := sizes.insert k
  let mut count := 0
  let mut last := 0
  for x in requests do
    let some d := padding x.1 x.2
      | throw (IO.userError s!"Failed padding request {x}")
    let k := d.size 100
    unless 96*P < k && k < 30000*P && k%2 == 1 do
      throw (IO.userError s!"Bad padding size {k}")
    sizes := sizes.insert k
    count := count + 1
  for k in sizes do
    last := max last k
  if args == ["--splits"] then
    for k in sizes.toList.mergeSort do IO.println k
    return
  IO.println s!"{mainSizes.length} main removals, {count} successful requests"
  IO.println s!"{sizes.size} distinct splits, last digit at {last}"
  unless count == 93381 && sizes.size == 78452 && last == 136891954321577002810736641 do
    throw (IO.userError "Unexpected counts or largest removal")
  IO.println "Finite replay passed."
