module

public import OctalGame.Finite

@[expose] public section

/-!
The requests with candidates of the form S in Lemma 2.

The numbers c that an S removal has to avoid are the same for all requests.
The three lists contain the odd ones among them in the three intervals that
belong to the first three fixed types. For positive c the request is at a
fixed type (r, v), and r - v < c ≤ r; no odd number in this interval has to
be avoided.

It is proved below that the lists are complete, for both reasons for which a
candidate can fail: it has a match, or it violates (4).
-/

namespace OctalGame.Direct.Certificate

def first : List Int :=
  [-531555, -531367, -531111, -530961, -530765, -528923, -528551,
   -528459, -528447, -528077, -527915, -527809, -526675]

def second : List Int :=
  [-565875, -565717, -565223, -565073, -564987, -561827, -561647,
   -561119, -561089, -560981, -560687, -560311, -559945]

def third : List Int :=
  [-597437, -597265, -597249, -597115, -596903, -595121, -594649,
   -594401, -593877, -593691, -593405, -592935, -592621]

/-- This is true for every c that an S removal has to avoid. It is also true for
some other numbers, so only the value false is used. -/
def possible (c : Int) : Bool :=
  if c%2 ≠ 1 then true
  else if c > 0 then controls.all fun x => decide (c ≤ (x.1:Int)-x.2 ∨ (x.1:Int) < c)
  else if -534528 < c ∧ c < -526336 then first.contains c
  else if -567297 < c ∧ c < -559105 then second.contains c
  else if -600064 < c ∧ c < -591872 then third.contains c
  else true

set_option maxHeartbeats 4000000 in
theorem covers_pairs : ∀ x ∈ small, ∀ y ∈ small,
    possible (pairShift x y) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem covers_exclusions : ∀ x ∈ small, ∀ y ∈ live,
    possible ((y.1:Int)-x.1-(x.2 ^^^ y.2 : Nat)) = true := by
  decide +kernel

def safe (c : Int) : Bool :=
  decide (-(N:Int) < c ∧ c < N ∧ c%2=1) && !possible c

theorem safe_free {c : Int} (ok : safe c = true) : (Shift.mk 0 c).free = true := by
  obtain ⟨shape, neg⟩ := (Bool.and_eq_true _ _).mp ok
  have hc : possible c ≠ true := Bool.eq_false_iff.mp ((Bool.not_eq_true' _).mp neg)
  obtain ⟨lo, hi, odd⟩ := of_decide_eq_true shape
  have rng : (Shift.mk 0 c).inRange = true := by
    exact decide_eq_true ⟨lo,hi,.inl rfl⟩
  have parity : (Shift.mk 0 c).size 100 % 2 = 1 := by
    unfold Shift.size
    simp only [if_true]
    octal_omega
  unfold Shift.free Shift.allowed
  simp only [rng, parity, if_true, Bool.and_eq_true, beq_self_eq_true, true_and,
    List.all_eq_true, bne_iff_ne]
  constructor
  · intro x hx y hy e
    exact hc (e.symm ▸ covers_exclusions x hx y hy)
  · intro x hx y hy e
    exact hc (e.symm ▸ covers_pairs x hx y hy)

end OctalGame.Direct.Certificate
