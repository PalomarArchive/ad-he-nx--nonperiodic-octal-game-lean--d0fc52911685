module

public import OctalGame.Data

@[expose] public section

/-!
The game of §4. The numbers c are integers, and a removal is turned into a
natural number only at the end. The sets W and V are given by conditions,
because they contain long intervals.
-/

namespace OctalGame.Direct

def W (k : Nat) : Prop :=
  0 < k ∧ k < 16*P ∧ k ≠ P+R 1 ∧ (k = P ∨ k%P ≠ 0)

def longSteps : List Nat := registers.map fun s => 50*P + s.b - s.a

def V (k : Nat) : Prop :=
  k%P ≠ 0 ∧
  ((k < 8*P ∧ k ≠ P+D ∧ (k < 2*P ∨ k%P ≠ P-D)) ∨
   (((30*P < k ∧ k < 31*P) ∨ (60*P < k ∧ k < 61*P)) ∧
     k%P ≠ P-D ∧ k%P ≠ P-R 1) ∨
   k ∈ longSteps)

theorem long_steps :
    longSteps.Nodup ∧ ∀ k ∈ longSteps, 49*P < k ∧ k < 51*P ∧ k%P ≠ 0 := by
  decide +kernel

theorem V_lt {k : Nat} (h : V k) : k < 61*P := by
  rcases h.2 with h | h | h
  · omega
  · omega
  · have := long_steps.2 k h
    omega

/-- The removal S(e, c) for j = 0 and T(e, j, c) for j ≥ 2, without the number e. -/
structure Shift where
  j : Nat
  c : Int
  deriving DecidableEq, Repr

def Shift.size (d : Shift) (e : Nat) : Nat :=
  ((e : Int)*P + d.c - (if d.j = 0 then 0 else (R d.j : Int))).toNat

def Shift.inRange (d : Shift) : Bool :=
  decide (-(N : Int) < d.c ∧ d.c < (N : Int) ∧
    (d.j = 0 ∨ (2 ≤ d.j ∧ d.j ≤ N-2 ∧ (d.j ≠ 2 ∨ d.c ≠ 0))))

def pairShift (x y : Mark) : Int := ((x.2 ^^^ y.2 : Nat) : Int) - x.1 - y.1
def singleShift (j : Nat) (x : Mark) : Int := ((j ^^^ x.2 : Nat) : Int) - x.1

/-- The removal is admissible: it is odd and satisfies the condition (4) or (5)
that belongs to its form. -/
def Shift.allowed (d : Shift) : Bool :=
  d.inRange && d.size 100 % 2 == 1 &&
  if d.j = 0 then
    small.all fun x => live.all fun y => d.c != (y.1 : Int) - x.1 - (x.2 ^^^ y.2 : Nat)
  else
    live.all fun y => d.c != (y.1 : Int) - (d.j ^^^ y.2 : Nat)

def Shift.free (d : Shift) : Bool :=
  d.allowed &&
  if d.j = 0 then
    small.all fun x => small.all fun y => d.c != pairShift x y
  else
    small.all fun x => d.c != singleShift d.j x

/-- The match that is stated for a main removal. It is not a part of the rules,
and a player may split the remaining counters in any way. -/
inductive Match where
  | single (x : Mark)
  | pair (x y : Mark)
  deriving DecidableEq, Repr

structure Main where
  e : Nat
  shift : Shift
  expected : Match
  deriving DecidableEq, Repr

def seed (e r : Nat) : Main := ⟨e, ⟨r,r⟩, .single (0,0)⟩

def relay (s : Nat) (src : Register) : Main :=
  ⟨98, ⟨s ^^^ src.t, (s : Int) - src.b⟩, .single (src.b,src.t)⟩

def combine (s : Side) : Main :=
  ⟨if s.second then 798 else 750, ⟨0, (s.residue : Int) - s.x - s.y⟩,
    .pair (s.x,s.u) (s.y,s.v)⟩

def mainMoves : List Main :=
  controls.map (fun x => seed 497 x.1) ++
  [reg1,reg2,reg3].flatMap (fun s => [seed (C s.i - 53) s.a, seed (C s.i - 12) s.b]) ++
  sides.flatMap (fun s => [combine s, relay s.x s.p, relay s.y s.q])

def mainSizes := mainMoves.map fun x => x.shift.size x.e
def auxSizes : List Nat := [100*P-D-2*U, 100*P-D-3*R 1]

/-- The candidates for a request, in the order of the numbers w₀, …, w₇. -/
def candidates (r h : Nat) : List Shift :=
  if r%2 = h%2 then
    masks.map fun w =>
      let j := 32*m+w
      ⟨j,(r : Int) - (j ^^^ h : Nat)⟩
  else if r ≥ 256*m then [⟨0,(r : Int) - h⟩]
  else controls.map fun x => ⟨0,(r : Int) - x.1 - (x.2 ^^^ h : Nat)⟩

def padding (r h : Nat) : Option Shift := (candidates r h).find? Shift.free

/-- The set K. Every request has a free candidate; this is proved in
KernelPadding.lean and is not needed for the definition. -/
def K (k : Nat) : Prop :=
  k ∈ mainSizes ∨ k ∈ auxSizes ∨
  ∃ r h d, Request r h ∧ padding r h = some d ∧ k = d.size 100

theorem main_bounds :
    mainSizes.length = 38 ∧ mainSizes.Nodup ∧
    (∀ k ∈ mainSizes, 96*P < k ∧ k < 30000*P ∧ k%2 = 1) ∧
    (∀ k ∈ auxSizes, 96*P < k ∧ k < 30000*P ∧ k%2 = 1) := by
  decide +kernel

theorem padding_bounds {r h : Nat} {d : Shift} (hd : padding r h = some d) :
    96*P < d.size 100 ∧ d.size 100 < 30000*P ∧ d.size 100 % 2 = 1 := by
  have free : d.free = true := List.find?_some hd
  have allowed := (Bool.and_eq_true _ _ |>.mp free).1
  have ok := (Bool.and_eq_true _ _ |>.mp allowed).1
  obtain ⟨shape, odd⟩ := (Bool.and_eq_true _ _ |>.mp ok)
  refine ⟨?_, ?_, by exact of_decide_eq_true (by simpa using odd)⟩
  all_goals
    simp only [Shift.inRange, decide_eq_true_eq] at shape
    unfold Shift.size
    unfold P
    split <;> unfold N m at shape <;> try unfold R L B N m
    all_goals omega

theorem split_bounds {k : Nat} (hk : K k) :
    96*P < k ∧ k < 30000*P ∧ k%2 = 1 := by
  rcases hk with h | h | ⟨r, v, d, _, hd, rfl⟩
  · exact main_bounds.2.2.1 k h
  · exact main_bounds.2.2.2 k h
  · exact padding_bounds hd

def game : Game where
  W := W
  V := V
  K := K
  cutoff := 30000*P
  whole_pos h := h.1
  one_pos := by
    intro k h
    by_cases hz : k = 0
    · exact False.elim (h.1 (by simp [hz]))
    · omega
  finite := by
    intro k h
    rcases h with hw | hv | hk
    · have := hw.2.1
      omega
    · have := V_lt hv
      omega
    · exact Nat.le_of_lt (split_bounds hk).2.1

theorem no_zero_split : ¬ game.K 0 := by
  intro h
  have := (split_bounds h).1
  omega

end OctalGame.Direct
