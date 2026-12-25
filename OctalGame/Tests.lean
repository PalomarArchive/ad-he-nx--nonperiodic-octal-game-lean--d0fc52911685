module

public import OctalGame.Schedule

@[expose] public section

/-! The two tests for each set Xᵢ and the labels that occur at both of them. -/
namespace OctalGame.Direct

def Side.succeeds (s : Side) (z : Nat) : Prop :=
  s.sum z ∨ (s.dst.i ≠ 6 ∧ z = s.dst.i)

structure Row where
  reg : Register
  lhs : Side
  rhs : Side
  deriving DecidableEq

def rows : List Row :=
  [⟨reg1, sides[0], sides[1]⟩, ⟨reg2, sides[2], sides[3]⟩,
   ⟨reg3, sides[4], sides[5]⟩, ⟨reg6, sides[6], sides[7]⟩]

theorem row_data :
    ∀ q ∈ rows, q.reg ∈ registers ∧ q.lhs ∈ sides ∧ q.rhs ∈ sides ∧
        q.lhs.dst = q.reg ∧ q.rhs.dst = q.reg ∧
        q.lhs.second = false ∧ q.rhs.second = true ∧
        0 < q.reg.a ∧ q.reg.a < m ∧ 0 < q.reg.b ∧ q.reg.b < m ∧
        q.reg.f < q.reg.t ∧ 50*P+q.reg.b-q.reg.a ∈ longSteps := by decide +kernel

theorem row_iff {q : Row} (hq : q ∈ rows) (z : Nat) :
    X q.reg.i z ↔ q.lhs.succeeds z ∧ q.rhs.succeeds z := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · change X 1 z ↔ (Sumset (X 2) (X 2) z ∨ (1 ≠ 6 ∧ z = 1)) ∧
        (Sumset (X 1) (X 3) z ∨ (1 ≠ 6 ∧ z = 1))
    simpa using row1 z
  · change X 2 z ↔ (Sumset (X 6) (X 2) z ∨ (2 ≠ 6 ∧ z = 2)) ∧
        (Sumset (X 1) (X 1) z ∨ (2 ≠ 6 ∧ z = 2))
    simpa using row2 z
  · change X 3 z ↔ (Sumset (X 6) (X 6) z ∨ (3 ≠ 6 ∧ z = 3)) ∧
        (Sumset (X 1) (X 2) z ∨ (3 ≠ 6 ∧ z = 3))
    simpa using row3 z
  · change X 6 z ↔ (Sumset (X 3) (X 3) z ∨ (6 ≠ 6 ∧ z = 6)) ∧
        (Sumset (X 1) (X 2) z ∨ (6 ≠ 6 ∧ z = 6))
    simpa using row6 z

theorem Side.active_success {s : Side} {b z : Nat} (h : s.active b z) :
    s.succeeds z := by
  unfold Side.active at h
  unfold Side.succeeds
  split at h <;> rcases h with a | a
  all_goals first | exact .inl a.1 | exact .inr a.1

theorem Side.band {s : Side} {b z : Nat} (h : s.active b z) (hz : 0 < z) :
    (if s.second then C z-9 ≤ b ∧ b ≤ C z else C z-50 ≤ b ∧ b ≤ C z-41) := by
  unfold Side.active at h
  cases flag : s.second <;> simp only [flag, Bool.false_eq_true, if_true, if_false] at h ⊢ <;>
    (rcases h with ⟨_, hl, hu⟩ | ⟨_, hl, hu⟩ <;> omega)

theorem Side.time {s : Side} {b z : Nat} (h : s.active b z) (hz : 0 < z) :
    C z-50 ≤ b ∧ b ≤ C z := by
  have := s.band h hz
  split at this <;> omega

theorem Side.start_left {s : Side} {z : Nat} (hs : s.second = false)
    (h : s.succeeds z) : s.active (C z-50) z := by
  unfold Side.active
  rw [if_neg (by simp [hs])]
  rcases h with a | a
  · exact .inl ⟨a, by omega, by omega⟩
  · exact .inr ⟨a, by omega, by omega⟩

private theorem isolation :
    ∀ s ∈ sides, (∀ x ∈ controls, x.1 ≠ s.residue) ∧
      ∀ t ∈ sides, (s.residue = t.residue → t = s) ∧ s.residue ≠ t.x ∧ s.residue ≠ t.y := by
  decide +kernel

theorem high_at_side {b v : Nat} {s : Side} (hs : s ∈ sides) :
    High b s.residue v ↔ ∃ z, 0 < z ∧ s.active b z ∧ v = s.label b z := by
  constructor
  · rintro (⟨hc, _⟩ | ⟨t, ht, eq, h⟩ | ⟨t, ht, z, _, _, h⟩)
    · exact False.elim ((isolation s hs).1 _ hc rfl)
    · rw [(isolation s hs).2 t ht |>.1 eq] at h
      exact h
    · rcases h with h | h
      · exact False.elim (((isolation s hs).2 t ht).2.1 h.1)
      · exact False.elim (((isolation s hs).2 t ht).2.2 h.1)
  · exact fun h => .inr (.inl ⟨s, hs, rfl, h⟩)

set_option maxHeartbeats 1500000 in
theorem label_order :
    ∀ x ∈ live, ∀ y ∈ live, x.1 = y.1 → x.2 < y.2 →
      ∃ q ∈ rows, x.1 = q.reg.b ∧ x.2 = q.reg.f ∧ y.2 = q.reg.t := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem shared_labels :
    ∀ x ∈ live, ∀ y ∈ live, x.1 ≠ y.1 → x.2 = y.2 →
      ∃ q ∈ rows, x.2 = q.reg.f ∧
        ((x.1 = q.reg.a ∧ y.1 = q.reg.b) ∨ (x.1 = q.reg.b ∧ y.1 = q.reg.a)) := by
  decide +kernel

private theorem no_two_labels {b r h v : Nat} (h₁ : High b r h) (h₂ : High b r v)
    (lt : h < v) : False := by
  obtain ⟨q, hq, hr, _, _⟩ := label_order _ h₁.mem _ h₂.mem rfl lt
  obtain ⟨_, _, hs, _, dst, _, side, _⟩ := row_data q hq
  have eq : r = q.rhs.residue := by
    change r = q.reg.b at hr
    simp [Side.residue, side, dst, hr]
  rw [eq] at h₁ h₂
  obtain ⟨z, hz, az, eh⟩ := (high_at_side hs).mp h₁
  obtain ⟨w, hw, aw, ev⟩ := (high_at_side hs).mp h₂
  have := Side.time az hz
  have := Side.time aw hw
  have same : z = w := by unfold C at *; omega
  subst w
  omega

theorem High.unique {b r h v : Nat} (h₁ : High b r h) (h₂ : High b r v) : h = v := by
  have lower : ¬ h < v := no_two_labels h₁ h₂
  have upper : ¬ v < h := no_two_labels h₂ h₁
  omega

theorem at_high {n v : Nat} (h : High (n/P) (n%P) v) : proposed n = P+v := by
  have := h.start
  unfold proposed late
  rw [if_neg (by omega), dif_pos (show ∃ x, High (n/P) (n%P) x from ⟨v,h⟩)]
  exact congrArg (P + ·) (High.unique (Classical.choose_spec _) h)

theorem high_of_value {n v : Nat} (hn : 10 ≤ n/P) (hv : proposed n = P+v) :
    High (n/P) (n%P) v := by
  have bd := Nat.mod_lt n (by decide : 0 < P)
  obtain ⟨x, hx⟩ := exception_after hn (by omega)
  have := at_high hx
  rwa [show v = x by omega]

end OctalGame.Direct
