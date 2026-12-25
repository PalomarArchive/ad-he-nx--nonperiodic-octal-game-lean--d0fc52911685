module

public import OctalGame.Sequence

@[expose] public section

/-! Arithmetic and moves in the opening blocks. -/

namespace OctalGame.Direct

/-- Replace the constants by their values and call omega. -/
macro "octal_omega" : tactic =>
  `(tactic| (try simp only [P, D, R, B, L, N, m] at *)
            <;> omega)

theorem at_block {n b r : Nat} (hb : n/P = b) (hr : n%P = r) (h : b ≤ 96) :
    proposed n = opening b r := by
  simp only [proposed, hb, hr, if_pos h]

theorem at_zero_block {n : Nat} (hn : n < P) : proposed n = n := by
  rw [at_block (b := 0) (r := n) (by octal_omega) (by octal_omega) (by decide)]
  simp [opening]

theorem at_multiple {n : Nat} (hr : n%P = 0) (hb : 1 ≤ n/P) (ht : n/P ≤ 9) :
    proposed n = P := by
  rw [at_block rfl hr (by omega)]
  simp [opening, hb, ht]

theorem at_late_multiple {n : Nat} (hr : n%P = 0) (hb : 10 ≤ n/P) :
    proposed n = 0 := (zeros (by octal_omega)).mpr (Nat.dvd_iff_mod_eq_zero.mpr hr)

theorem at_unmarked {n r : Nat} (hr : n%P = r) (hb : n/P ≤ 96)
    (pos : 0 < r) (un : ¬ marked r) : proposed n = r := by
  rw [at_block rfl hr hb]
  simp [opening, un, Nat.ne_of_gt pos]

theorem at_middle {n r : Nat} (hr : n%P = r) (lo : 4 ≤ n/P)
    (hi : n/P ≤ 96) (pos : 0 < r) : proposed n = r := by
  rw [at_block rfl hr hi]
  unfold opening
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem at_low {j : Nat} (hj : 1 ≤ j) (hn : j < N) :
    proposed (P+R j) = if j = 1 then 0 else R (j-1) := by
  have sm : slot (R j) j := ⟨hj, hn, rfl⟩
  have bd := slot_bounds sm
  rw [at_block (b := 1) (r := R j) (by octal_omega) (by octal_omega) (by decide)]
  unfold opening
  rw [if_neg (by octal_omega), if_pos ⟨rfl, marked_of_slot sm⟩, index_of_slot sm]
  split <;> octal_omega

theorem at_A {n j : Nat} (hb : n/P = 2 ∨ n/P = 3) (hr : n%P = R j)
    (hj : 1 ≤ j) (hn : j ≤ N-2) : proposed n = P+j := by
  have sm : slot (R j) j := ⟨hj, by octal_omega, rfl⟩
  have bd := slot_bounds sm
  rw [at_block rfl hr (by omega)]
  unfold opening
  rw [if_neg (by octal_omega), if_neg (by omega),
      if_pos ⟨hb, marked_of_slot sm, by rw [index_of_slot sm]; exact hn⟩, index_of_slot sm]

theorem at_last {n : Nat} (hb : n/P = 2 ∨ n/P = 3) (hr : n%P = R (N-1)) :
    proposed n = R (N-1) := by
  have sm : slot (R (N-1)) (N-1) := ⟨by decide, by decide, rfl⟩
  have bd := slot_bounds sm
  rw [at_block rfl hr (by omega)]
  unfold opening
  rw [if_neg (by octal_omega), if_neg (by omega), if_neg]
  rw [index_of_slot sm]
  octal_omega

theorem large_early {t : Nat} (ht : t/P ≤ 96) (h : P ≤ proposed t) :
    (proposed t = P ∧ t%P = 0) ∨
    (proposed t = P + index (t%P) ∧ marked (t%P) ∧ 1 ≤ index (t%P)) := by
  have hr := Nat.mod_lt t (by decide : 0 < P)
  revert h
  rw [at_block rfl rfl ht]
  unfold opening
  split
  · next cond => exact fun _ => .inl ⟨rfl, cond.1⟩
  · split
    · split <;> octal_omega
    · split
      · next cond => exact fun _ => .inr ⟨rfl, cond.2.1, cond.2.1.1⟩
      · omega

/-- A value below P is ordinary or belongs to one of the low exceptions. -/
theorem low_cases {t : Nat} (h : proposed t < P) :
    proposed t = t%P ∨ (t = P + R 1 ∧ proposed t = 0) ∨
    (∃ j, 2 ≤ j ∧ j < N ∧ t = P + R j ∧ proposed t = R (j-1)) := by
  revert h
  unfold proposed
  split
  · unfold opening
    split
    · omega
    · split
      · next cond =>
        obtain ⟨hb, mark⟩ := cond
        obtain ⟨hj, hn, hr⟩ := mark
        split
        · next hi =>
          rw [hi] at hr
          exact fun _ => .inr (.inl ⟨by octal_omega, rfl⟩)
        · exact fun _ => .inr (.inr ⟨index (t%P), by omega, hn, by octal_omega, by octal_omega⟩)
      · split
        · omega
        · exact fun _ => .inl rfl
  · unfold late
    split
    · omega
    · exact fun _ => .inl rfl

theorem short_step {k : Nat} (hk : 0 < k) (hp : k < P) : V k := by
  unfold V
  exact ⟨by octal_omega, .inl ⟨by octal_omega, by octal_omega, .inl (by octal_omega)⟩⟩

theorem step_from {n t v : Nat} (ht : 0 < t) (hn : t < n) (hv : V (n-t))
    (eq : proposed t = v) : Available game proposed n v :=
  .inr (.inl ⟨n-t, t, hv, ht, by omega, eq.symm⟩)

theorem whole_option {n : Nat} (h : W n) : Available game proposed n 0 :=
  .inl ⟨h, rfl⟩

/-- For n ≤ 96P there are no splits. -/
theorem early_options {n v : Nat} (h : n ≤ 96*P) (hv : Available game proposed n v) :
    (W n ∧ v = 0) ∨ ∃ t, 0 < t ∧ t < n ∧ V (n-t) ∧ proposed t = v := by
  rcases hv with a | ⟨k, t, hk, ht, eq, ev⟩ | ⟨k, i, j, hk, _, _, eq, _⟩
  · exact .inl a
  · have := game.one_pos hk
    exact .inr ⟨t, ht, by omega, by rw [show n-t = k by omega]; exact hk, ev.symm⟩
  · have := (split_bounds hk).1
    omega

private theorem avoid_offsets :
    ∀ k ∈ longSteps, k%P ≠ P-D ∧ k%P ≠ P-R 1 := by decide +kernel

theorem Z_step {k : Nat} (hk : V k) (h : k%P = P - R 1) : k < 8*P := by
  rcases hk.2 with a | a | a
  · exact a.1
  · exact False.elim (a.2.2 h)
  · exact False.elim ((avoid_offsets k a).2 h)

theorem A_step {k : Nat} (hk : V k) (h : k%P = P-D) : k < 2*P := by
  rcases hk.2 with a | a | a
  · omega
  · exact False.elim (a.2.1 h)
  · exact False.elim ((avoid_offsets k a).1 h)

def Zpos (n : Nat) : Prop := n%P = 0 ∧ 1 ≤ n/P ∧ n/P ≤ 9

def Apos (n : Nat) : Prop :=
  (n/P = 2 ∨ n/P = 3) ∧ marked (n%P) ∧ index (n%P) ≤ N-2

/-- A move to a single heap, or the removal of the whole heap, hits the residue
only in the opening. This is the last statement of Lemma 4. -/
theorem nonsplit_hit {n : Nat} (h : (W n ∧ n%P = 0) ∨
    ∃ t, 0 < t ∧ t < n ∧ V (n-t) ∧ proposed t = n%P) :
    Zpos n ∨ Apos n := by
  rcases h with ⟨hw, hr⟩ | ⟨t, _, ht, hv, eq⟩
  · have := hw.2.2.2
    exact .inl ⟨hr, by octal_omega, by octal_omega⟩
  · have low : proposed t < P := eq ▸ Nat.mod_lt n (by decide : 0 < P)
    rcases low_cases low with normal | ⟨et, zero⟩ | ⟨j, hj, hn, et, ex⟩
    · exact False.elim (hv.1 (by octal_omega))
    · have hstep := Z_step hv (by octal_omega)
      left
      unfold Zpos
      octal_omega
    · have hstep := A_step hv (by octal_omega)
      have sm : slot (n%P) (j-1) := ⟨by omega, by omega, by omega⟩
      right
      exact ⟨by octal_omega, marked_of_slot sm, by rw [index_of_slot sm]; omega⟩

theorem no_late_nonsplit_hit {n : Nat} (hn : 96*P < n) :
    ¬ ((W n ∧ n%P = 0) ∨ ∃ t, 0 < t ∧ t < n ∧ V (n-t) ∧ proposed t = n%P) := by
  intro h
  have hit := nonsplit_hit h
  unfold Zpos Apos at hit
  octal_omega

end OctalGame.Direct
