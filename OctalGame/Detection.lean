module

public import OctalGame.Gates

@[expose] public section

/-! If a sequence takes a certain value in an arithmetic progression exactly at
the powers of four, then it is not ultimately periodic. This is applied to the
game of the paper (namespace Direct) and to the example of the companion paper
(namespace Simulation). -/

namespace OctalGame

theorem UltimatelyPeriodic.map {α β : Sort _} {g : Nat → α}
    (h : UltimatelyPeriodic g) (f : α → β) :
    UltimatelyPeriodic (fun n => f (g n)) := by
  obtain ⟨a, p, hp, step⟩ := h
  exact ⟨a, p, hp, fun n hn => congrArg f (step n hn)⟩

theorem repeat_step {α : Sort _} {g : Nat → α} {a p : Nat}
    (h : ∀ n, a ≤ n → g (n+p) = g n) (k n : Nat) (hn : a ≤ n) :
    g (n+k*p) = g n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih]

/-- For every p > 0 there are arbitrarily large powers of four z such that z + p
is not a power of four. -/
theorem power_gap (a p : Nat) (hp : 0 < p) :
    ∃ z, a ≤ z ∧ 0 < z ∧ X 1 z ∧ ¬ X 1 (z+p) := by
  let e := a + p
  have large : e < 4^e := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide) e)
  have he : a + p < 4^e := large
  refine ⟨4^e, by omega, by omega, ⟨e, by simp⟩, ?_⟩
  rintro ⟨j, hj⟩
  rw [Nat.one_mul] at hj
  by_cases le : j ≤ e
  · have := Nat.pow_le_pow_right (n := 4) (by decide) le
    omega
  · have h : 4^(e+1) ≤ 4^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at h
    omega

theorem powers_not_periodic : ¬ UltimatelyPeriodic (X 1) := by
  rintro ⟨a, p, hp, step⟩
  obtain ⟨z, ha, _, hz, hgap⟩ := power_gap a p hp
  exact hgap ((step z ha).symm ▸ hz)

/-- The general argument for an arithmetic progression. The offset may be
negative, so the two conditions are only required for positive z. -/
theorem detection_not_periodic {α : Sort _} {g : Nat → α} (test : α → Prop)
    (heap : Nat → Nat) (stride : Nat)
    (grows : ∀ z, 0 < z → z ≤ heap z)
    (shift : ∀ z p, 0 < z → heap (z+p) = heap z + stride*p)
    (detect : ∀ z, 0 < z → (test (g (heap z)) ↔ X 1 z)) :
    ¬ UltimatelyPeriodic g := by
  rintro ⟨a, p, hp, step⟩
  obtain ⟨z, ha, hz, hx, hgap⟩ := power_gap a p hp
  apply hgap
  apply (detect (z+p) (by omega)).mp
  rw [shift z p hz, repeat_step step stride _ (Nat.le_trans ha (grows z hz))]
  exact (detect z hz).mpr hx

namespace Direct

def P : Nat := 2^72
def C (z : Nat) : Nat := 10000*z - 1000
def heap (z : Nat) := C z * P + 1417

/-- The displayed equivalence in Theorem 1 of the paper, for a sequence g. -/
def Detects (g : Nat → Nat) : Prop :=
  ∀ z, 0 < z → (g (heap z) = P + 797 ↔ X 1 z)

theorem Detects.nonperiodic {g : Nat → Nat} (h : Detects g) :
    ¬ UltimatelyPeriodic g := by
  apply detection_not_periodic (fun x => x = P + 797) heap (10000*P) _ _ h
  · intro z hz
    unfold heap C P
    omega
  · intro z p hz
    unfold heap C P
    omega

theorem refute {G : Game} (h : Detects (nim G)) : ¬ AllFiniteOctalPeriodic :=
  fun universal => h.nonperiodic (universal G)

end Direct

namespace Simulation

/-- The constants of the companion paper for its example with d = 12 and o = 9. -/
def H : Nat := 2000 * (12 + 1)
def Q : Nat := 2^11 * 2^(2*12+4)
def m : Nat := 2 * Q
def M : Nat := 64 * m * 2^(4*12+4)
def N : Nat := 1024 * M
def B : Nat := 2^16 * N^2
def P : Nat := N * B
def heap (z : Nat) : Nat := (10 * H * z - H + 200*9 + 300) * P

def Wins (g : Nat → Nat) (n : Nat) : Prop := g n ≠ 0

/-- If the equivalence in Theorem 4 of the companion paper holds for this example,
then the outcomes are not ultimately periodic. -/
theorem outcome_nonperiodic {Y : Nat → Language} (h : Example12 Y)
    {g : Nat → Nat} (observe : ∀ z, 0 < z → (g (heap z) ≠ 0 ↔ Y 9 z)) :
    ¬ UltimatelyPeriodic (Wins g) := by
  apply detection_not_periodic (fun x : Prop => x) heap (10*H*P)
  · intro z hz
    unfold heap H P B N M m Q
    omega
  · intro z p hz
    unfold heap H P B N M m Q
    omega
  · intro z hz
    exact (observe z hz).trans (h.tests z).1

theorem refute {Y : Nat → Language} (h : Example12 Y) {G : Game}
    (observe : ∀ z, 0 < z → (nim G (heap z) ≠ 0 ↔ Y 9 z)) :
    ¬ AllFiniteOctalPeriodic :=
  fun universal => outcome_nonperiodic h observe ((universal G).map (fun v => v ≠ 0))

end Simulation
end OctalGame
