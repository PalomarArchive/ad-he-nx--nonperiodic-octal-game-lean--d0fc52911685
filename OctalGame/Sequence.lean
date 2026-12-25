module

public import OctalGame.Code

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
The sequence g* of §3, which is called `proposed` here. It is defined
without the recurrence. The bound and the equivalence of Theorem 1 are proved
for g* in this file; the later files prove that g* is the nim-sequence.
-/

namespace OctalGame.Direct

def slot (r j : Nat) : Prop := 1 ≤ j ∧ j < N ∧ r = R j

def index (r : Nat) : Nat := (r - R 1) / D + 1

theorem index_of_slot {r j : Nat} (h : slot r j) : index r = j := by
  obtain ⟨hj, _, rfl⟩ := h
  unfold index
  rw [R_linear hj, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by decide : 0 < D)]
  omega

def marked (r : Nat) : Prop := slot r (index r)

theorem marked_of_slot {r j : Nat} (h : slot r j) : marked r := by
  unfold marked
  rw [index_of_slot h]
  exact h

theorem slot_bounds {r j : Nat} (h : slot r j) : D < r ∧ r < P := by
  rcases h with ⟨hj, hN, rfl⟩
  unfold R D L B N m P
  unfold N m at hN
  omega

open Classical in
noncomputable def opening (b r : Nat) : Nat :=
  if r = 0 ∧ 1 ≤ b ∧ b ≤ 9 then P
  else if b = 1 ∧ marked r then
    if index r = 1 then 0 else r-D
  else if (b = 2 ∨ b = 3) ∧ marked r ∧ index r ≤ N-2 then P + index r
  else r

def Side.sum (s : Side) := Sumset (X s.p.i) (X s.q.i)

def Side.active (s : Side) (b z : Nat) : Prop :=
  let center := C z
  let seedHere := s.dst.i ≠ 6 ∧ z = s.dst.i
  if s.second then
    (s.sum z ∧ center-2 ≤ b ∧ b ≤ center) ∨
    (seedHere ∧ center-9 ≤ b ∧ b ≤ center)
  else
    (s.sum z ∧ center-50 ≤ b ∧ b ≤ center-48) ∨
    (seedHere ∧ center-50 ≤ b ∧ b ≤ center-41)

open Classical in
noncomputable def Side.label (s : Side) (b z : Nat) : Nat :=
  if s.second = true ∧ b = C z ∧ X s.dst.i z then s.dst.t else s.dst.f

/-- After the opening there is a high value with the label h at residue r in block
b: the eight fixed types, the tests and the copies. -/
def High (b r h : Nat) : Prop :=
  ((r,h) ∈ controls ∧ 500 ≤ b ∧ b ≤ 509) ∨
  (∃ s ∈ sides, r = s.residue ∧ ∃ z, 0 < z ∧ s.active b z ∧ h = s.label b z) ∨
  (∃ s ∈ sides, ∃ z, 0 < z ∧ (b = C z + 100 ∨ b = C z + 101) ∧
     ((r = s.x ∧ h = s.u ∧ X s.p.i z) ∨ (r = s.y ∧ h = s.v ∧ X s.q.i z)))

private theorem labels :
    (∀ x ∈ controls, x ∈ live) ∧
    (∀ s ∈ sides, (s.residue,s.dst.f) ∈ live ∧
      (s.second = true → (s.residue,s.dst.t) ∈ live) ∧
      (s.x,s.u) ∈ live ∧ (s.y,s.v) ∈ live) := by
  decide +kernel

theorem High.mem {b r h : Nat} (hh : High b r h) : (r,h) ∈ live := by
  rcases hh with ⟨hc, _⟩ | ⟨s, hs, rfl, z, _, _, rfl⟩ | ⟨s, hs, z, _, _, h⟩
  · exact labels.1 _ hc
  · have l := labels.2 s hs
    unfold Side.label
    split
    · next cond => exact l.2.1 cond.1
    · exact l.1
  · rcases h with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · exact (labels.2 s hs).2.2.1
    · exact (labels.2 s hs).2.2.2

theorem High.bounds {b r h : Nat} (hh : High b r h) :
    0 < r ∧ r < N ∧ 0 < h ∧ h < N := table_shapes.2.2.2.1 _ hh.mem

open Classical in
noncomputable def late (b r : Nat) : Nat :=
  if ex : ∃ h, High b r h then P + Classical.choose ex else r

noncomputable def proposed (n : Nat) : Nat :=
  if n / P ≤ 96 then opening (n / P) (n % P) else late (n / P) (n % P)

theorem proposed_bound (n : Nat) : proposed n < P + N := by
  have hr := Nat.mod_lt n (by decide : 0 < P)
  have hn : 2 < N := by decide
  unfold proposed
  split
  · unfold opening
    split
    · omega
    · split
      · split <;> omega
      · split <;> omega
  · unfold late
    split
    · next ex => have := (Classical.choose_spec ex).bounds; omega
    · omega

theorem zeros {n : Nat} (hn : 10*P ≤ n) : proposed n = 0 ↔ P ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have hb : 10 ≤ n / P := (Nat.le_div_iff_mul_le (by decide : 0 < P)).mpr hn
  unfold proposed
  split
  · unfold opening
    split
    · omega
    · split
      · omega
      · split <;> omega
  · unfold late
    split
    · next ex =>
      have := (Classical.choose_spec ex).bounds
      have : 0 < P := by decide
      omega
    · rfl

/-- The row G₁. Its residue 1417 does not occur anywhere else in the tables. -/
def G1 : Side := ⟨reg1, true, reg1, reg3, 5359, 956, 4493, 1589⟩

private theorem isolate :
    G1 ∈ sides ∧ (∀ x ∈ controls, x.1 ≠ 1417) ∧
    ∀ s ∈ sides, (1417 = s.residue → s = G1) ∧ 1417 ≠ s.x ∧ 1417 ≠ s.y := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem high_G1 {z h : Nat} (hz : 0 < z) :
    High (C z) 1417 h ↔ G1.active (C z) z ∧ h = G1.label (C z) z := by
  constructor
  · rintro (⟨hc, _⟩ | ⟨s, hs, hr, w, hw, act, eh⟩ | ⟨s, hs, w, _, _, he⟩)
    · exact False.elim (isolate.2.1 _ hc rfl)
    · have eq := (isolate.2.2 s hs).1 hr
      subst s
      have : z = w := by
        have a : (G1.sum w ∧ C w - 2 ≤ C z ∧ C z ≤ C w) ∨
            ((1 ≠ 6 ∧ w = 1) ∧ C w - 9 ≤ C z ∧ C z ≤ C w) := act
        rcases a with ⟨_, hl, hu⟩ | ⟨_, hl, hu⟩ <;> unfold C at hl hu <;> omega
      subst w
      exact ⟨act, eh⟩
    · rcases he with he | he
      · exact False.elim ((isolate.2.2 s hs).2.1 he.1)
      · exact False.elim ((isolate.2.2 s hs).2.2 he.1)
  · rintro ⟨a, e⟩
    exact .inr (.inl ⟨G1, isolate.1, rfl, z, hz, a, e⟩)

theorem G1_observation {z : Nat} (hz : 0 < z) :
    late (C z) 1417 = P + 797 ↔ X 1 z := by
  have label : G1.label (C z) z = 797 ↔ X 1 z := by
    unfold Side.label
    split <;> simp_all [G1, reg1]
  have active : X 1 z → G1.active (C z) z := by
    intro hx
    have hg := ((row1 z).mp hx).2
    change (Sumset (X 1) (X 3) z ∧ C z-2 ≤ C z ∧ C z ≤ C z) ∨
      ((1 ≠ 6 ∧ z = 1) ∧ C z-9 ≤ C z ∧ C z ≤ C z)
    rcases hg with h | h
    · exact .inl ⟨h, by omega, by omega⟩
    · exact .inr ⟨⟨by decide, h⟩, by omega, by omega⟩
  unfold late
  split
  · next ex =>
    have he := ((high_G1 hz).mp (Classical.choose_spec ex)).2
    rw [he, Nat.add_left_cancel_iff]
    exact label
  · next ne =>
    constructor
    · unfold P
      omega
    · intro hx
      exact False.elim (ne ⟨797, (high_G1 hz).mpr ⟨active hx, (label.mpr hx).symm⟩⟩)

theorem proposed_detects : Detects proposed := by
  intro z hz
  have hb : heap z / P = C z := by unfold heap P; omega
  have hr : heap z % P = 1417 := by unfold heap P; omega
  have hlarge : ¬ C z ≤ 96 := by unfold C; omega
  unfold proposed
  rw [hb, hr, if_neg hlarge]
  exact G1_observation hz

theorem proposed_nonperiodic : ¬ UltimatelyPeriodic proposed :=
  proposed_detects.nonperiodic

theorem proposed_outcome_periodic : UltimatelyPeriodic (fun n => proposed n ≠ 0) := by
  refine ⟨10*P, P, by decide, fun n hn => ?_⟩
  apply propext
  simp only [Ne, zeros hn, zeros (show 10*P ≤ n+P by omega),
    Nat.dvd_iff_mod_eq_zero, Nat.add_mod_right]

/-- If g* satisfies the recurrence, then not every finite octal game is
ultimately periodic. The assumption is proved in Verified.lean. -/
theorem refute_of_mex (h : IsNim game proposed) : ¬ AllFiniteOctalPeriodic := by
  apply Direct.refute (G := game)
  rw [h.identify]
  exact proposed_detects

end OctalGame.Direct
