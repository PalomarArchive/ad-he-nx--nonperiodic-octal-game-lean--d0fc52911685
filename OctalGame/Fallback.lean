module

public import OctalGame.Sieve

@[expose] public section

/-!
If the first candidate for a request (r, h) is not free, then h is determined
by r and c, and it is checked that another candidate is free. In this way the
checks run over the short lists of numbers that have to be avoided and not
over all 93,381 requests.
-/

namespace OctalGame.Direct.Certificate

/-- The test for all requests (r, h) with c = r - base - h. The equality excludes
the cases in which toNat turns a negative number into 0. -/
def inverse (base : Nat) (test : Nat → Nat → Bool) (c : Int) : Bool :=
  live.all fun x =>
    let h := ((x.1:Int)-base-c).toNat
    if (x.1:Int)-base-c = h ∧ h < x.2 ∧ (x.1,h) ∉ live then test x.1 h else true

theorem inverse_sound {base r h : Nat} {test : Nat → Nat → Bool} {c : Int}
    (checked : inverse base test c = true)
    (req : Request r h) (eq : c = (r:Int) - base - h) : test r h = true := by
  obtain ⟨v, mem, lt⟩ := req.1
  have item := List.all_eq_true.mp checked (r,v) mem
  have back : (r:Int)-base-c = h := by omega
  simp only [back, Int.toNat_natCast, lt, req.2] at item
  exact item

def sc (r h e q : Nat) : Int := (r:Int)-e-((q ^^^ h : Nat) : Int)
def backupS (r h : Nat) : Bool :=
  safe (sc r h 557057 10239) || safe (sc r h 589824 8874)

def tc (r h j : Nat) : Shift :=
  ⟨j, (r:Int) - ((j ^^^ h : Nat) : Int)⟩
def backupT (r h : Nat) : Bool :=
  if r%2=h%2 then (tc r h 67583).free else true

set_option maxHeartbeats 4000000 in
theorem s_rescue : ∀ c ∈ first, inverse 532480 backupS c = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem t_match_rescue : ∀ x ∈ small,
    inverse 65536 backupT (singleShift 65536 x) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem t_exclusion_rescue : ∀ y ∈ live,
    inverse 65536 backupT ((y.1:Int) - (65536 ^^^ y.2 : Nat)) = true := by
  decide +kernel

/-- If the binary digits of u and h do not overlap, then u ⊕ h = u + h. -/
theorem xor_aligned {u h k : Nat} (l : h < 2^k) (z : u%2^k=0) :
    u ^^^ h = u+h := by
  have lo : (u ^^^ h)%2^k = h := by
    rw [Nat.xor_mod_two_pow,z,Nat.mod_eq_of_lt l,Nat.zero_xor]
  have hi : (u ^^^ h)/2^k = u/2^k := by
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt l, Nat.xor_zero]
  have e := Nat.div_add_mod (u ^^^ h) (2^k)
  rw [hi,lo] at e
  have ueq := Nat.div_add_mod u (2^k)
  rw [z,Nat.add_zero] at ueq
  rw [ueq] at e
  exact e.symm

theorem found {r h : Nat} {d : Shift} (hd : d ∈ candidates r h) (ok : d.free = true) :
    ∃ a, padding r h = some a :=
  Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨d,hd,ok⟩)

end OctalGame.Direct.Certificate
