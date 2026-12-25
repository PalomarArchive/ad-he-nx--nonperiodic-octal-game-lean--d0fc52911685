module

public import OctalGame.OpeningFacts

@[expose] public section

/-! Moves with the values below the residue, for n in the opening. -/

namespace OctalGame.Direct

theorem local_step {k : Nat} (hr : k%P ≠ 0) (hb : k < 8*P) (hd : k ≠ P+D)
    (he : k < 2*P ∨ k%P ≠ P-D) : V k :=
  ⟨hr, .inl ⟨hb, hd, he⟩⟩

theorem first_range {n w : Nat} (hn : n ≤ P) (hw : w < n) :
    Available game proposed n w := by
  by_cases zero : w = 0
  · subst w
    apply whole_option
    unfold W
    octal_omega
  · apply step_from (t := w) (by omega) hw
    · exact short_step (by omega) (by omega)
    · exact at_zero_block (by omega)

/-- If w is one of the residues Rⱼ and w + D < P, then w + D is the next one. -/
theorem next_slot {r w : Nat} (hr : r < P) (eq : r = w+D) (h : marked w) :
    slot r (index w + 1) := by
  obtain ⟨hj, hn, e⟩ := h
  exact ⟨by omega, by octal_omega, by octal_omega⟩

theorem block_one_below {n w : Nat} (hn : n/P = 1) (hr : 0 < n%P)
    (hw : w < proposed n) : Available game proposed n w := by
  have bound : proposed n ≤ n%P := by
    rw [at_block hn rfl (by decide)]
    unfold opening
    rw [if_neg (by omega), if_neg (show ¬ ((1=2 ∨ 1=3) ∧ marked (n%P) ∧
        index (n%P) ≤ N-2) by omega)]
    split
    · split <;> omega
    · omega
  have pw := Nat.mod_lt n (by decide : 0 < P)
  by_cases zero : w = 0
  · subst w
    have ne : n ≠ P + R 1 := by
      intro e
      rw [e, at_low (by decide) (by decide), if_pos rfl] at hw
      omega
    apply whole_option
    exact ⟨by octal_omega, by octal_omega, ne, .inr (by omega)⟩
  by_cases gap : n%P = w+D
  · have un : ¬ marked w := by
      intro hm
      obtain ⟨hj, hj', e⟩ := next_slot pw gap hm
      have et : n = P + R (index w + 1) := by octal_omega
      rw [et, at_low hj hj', if_neg (by have := hm.1; omega), Nat.add_sub_cancel] at hw
      exact Nat.lt_irrefl _ (hm.2.2.symm ▸ hw)
    apply step_from (t := P+w) (by octal_omega) (by octal_omega)
    · exact short_step (by octal_omega) (by octal_omega)
    · exact at_unmarked (by octal_omega) (by octal_omega) (by omega) un
  · apply step_from (t := w) (by omega) (by octal_omega)
    · apply local_step <;> octal_omega
    · exact at_zero_block (by omega)

/-- The value 0, by removing the whole heap or by a move to the residue 0 in the
same block. -/
theorem later_zero {n : Nat} (hb : 2 ≤ n/P) (hr : 0 < n%P) :
    Available game proposed n 0 := by
  by_cases h : n < 16*P
  · exact whole_option ⟨by octal_omega, h, by octal_omega, .inr (by omega)⟩
  · apply step_from (t := n-n%P) (by octal_omega) (by octal_omega)
    · exact short_step (by octal_omega) (by octal_omega)
    · exact at_late_multiple (by octal_omega) (by octal_omega)

theorem later_below {n w : Nat} (hb : 2 ≤ n/P) (ht : n ≤ 96*P) (hw : w < n%P) :
    Available game proposed n w := by
  have bound := Nat.mod_lt n (by decide : 0 < P)
  by_cases hz : w = 0
  · subst w
    exact later_zero hb hw
  by_cases gap : n%P - w = P-D
  · have un : ¬ marked w := by
      intro hm
      have := slot_bounds hm
      octal_omega
    apply step_from (t := n-n%P+w) (by octal_omega) (by octal_omega)
    · exact short_step (by octal_omega) (by octal_omega)
    · exact at_unmarked (by octal_omega) (by octal_omega) (by omega) un
  by_cases early : n/P ≤ 7
  · apply step_from (t := w) (by omega) (by octal_omega)
    · apply local_step <;> octal_omega
    · exact at_zero_block (by omega)
  · apply step_from (t := n-n%P-3*P+w) (by octal_omega) (by octal_omega)
    · apply local_step <;> octal_omega
    · exact at_middle (by octal_omega) (by octal_omega) (by octal_omega) (by omega)

end OctalGame.Direct
