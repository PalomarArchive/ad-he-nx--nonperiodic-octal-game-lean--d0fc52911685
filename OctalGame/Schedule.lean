module

public import OctalGame.OpeningFacts

@[expose] public section

/-! The distances between the blocks of the high values after the opening. -/
namespace OctalGame.Direct

/-- The first possible block for z is C z - 50 + offset r. The offset is 0 for the
residues aᵢ, 41 for the residues bᵢ and 150 for the copies. -/
def offset (r : Nat) : Nat :=
  if 2*m ≤ r then 150 else if r ∈ registers.map Register.a then 0 else 41

theorem schedule_data :
    (∀ x ∈ controls, 256*m ≤ x.1) ∧
    ∀ s ∈ sides, s.residue < 256*m ∧ s.x < 256*m ∧ s.y < 256*m ∧
      offset s.residue = (if s.second then 41 else 0) ∧
      offset s.x = 150 ∧ offset s.y = 150 := by decide +kernel

theorem High.schedule {b r h : Nat} (hx : High b r h) :
    (256*m ≤ r ∧ 500 ≤ b ∧ b ≤ 509) ∨
    (r < 256*m ∧ ∃ z, 0 < z ∧ C z + offset r ≤ b+50 ∧ b+50 ≤ C z + offset r + 9) := by
  rcases hx with ⟨hc, l, u⟩ | ⟨s, hs, rfl, z, hz, act, _⟩ | ⟨s, hs, z, hz, eq, cp⟩
  · exact .inl ⟨schedule_data.1 _ hc, l, u⟩
  · obtain ⟨lo, _, _, off, _, _⟩ := schedule_data.2 s hs
    refine .inr ⟨lo, z, hz, ?_⟩
    rw [off]
    have lower : 50 ≤ C z := by unfold C; omega
    unfold Side.active at act
    cases flag : s.second <;> simp only [flag, Bool.false_eq_true, if_true, if_false] at act ⊢
    all_goals
      rcases act with ⟨_, hl, hu⟩ | ⟨_, hl, hu⟩ <;> omega
  · obtain ⟨_, ux, uy, _, ox, oy⟩ := schedule_data.2 s hs
    rcases cp with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact .inr ⟨ux, z, hz, by omega, by omega⟩
    · exact .inr ⟨uy, z, hz, by omega, by omega⟩

theorem High.start {b r h : Nat} (hx : High b r h) : 500 ≤ b := by
  rcases hx.schedule with ctrl | ⟨_, z, hz, lo, _⟩
  · omega
  · unfold C at lo
    omega

theorem no_thirty {b b' r h h' : Nat} (hx : High b r h) (hy : High b' r h')
    (diff : b' = b + 30) : False := by
  rcases hx.schedule with ctrl | ⟨u, z, hz, lo, hi⟩ <;>
    rcases hy.schedule with ctrl' | ⟨u', z', hz', lo', hi'⟩
  · omega
  · omega
  · omega
  · unfold C at lo hi lo' hi'
    omega

theorem exception_after {t : Nat} (ht : 10 ≤ t/P) (he : proposed t ≠ t%P) :
    ∃ h, High (t/P) (t%P) h := by
  unfold proposed at he
  split at he
  · unfold opening at he
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at he
    exact False.elim (he rfl)
  · unfold late at he
    split at he
    · assumption
    · exact False.elim (he rfl)

theorem ordinary_outside {t : Nat} (ht : 10 ≤ t/P) (hr : N ≤ t%P) :
    proposed t = t%P := by
  apply Classical.byContradiction
  intro he
  obtain ⟨v, high⟩ := exception_after ht he
  exact Nat.not_lt_of_ge hr high.bounds.2.1

end OctalGame.Direct
