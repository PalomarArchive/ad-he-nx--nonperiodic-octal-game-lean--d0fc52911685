module

public import OctalGame.SmallOptions

@[expose] public section

/-! The remaining values at the exceptional places of the opening. -/

namespace OctalGame.Direct

theorem Z_below {n w : Nat} (hr : n%P = 0) (lo : 2 ≤ n/P) (hi : n/P ≤ 9)
    (hw : w < P) : Available game proposed n w := by
  by_cases zero : w = 0
  · subst w
    apply step_from (t := P+R 1) (by decide) (by octal_omega)
    · apply local_step <;> octal_omega
    · exact at_low (by decide) (by decide)
  by_cases edge : w = D ∨ w = P-D
  · have un : ¬ marked w := by
      intro hm
      obtain ⟨j, h, e⟩ := hm
      octal_omega
    apply step_from (t := n-P+w) (by octal_omega) (by octal_omega)
    · exact short_step (by octal_omega) (by octal_omega)
    · exact at_unmarked (by octal_omega) (by octal_omega) (by omega) un
  by_cases last : n/P = 9
  · apply step_from (t := 5*P+w) (by octal_omega) (by octal_omega)
    · apply local_step <;> octal_omega
    · exact at_middle (by octal_omega) (by octal_omega) (by octal_omega) (by omega)
  · apply step_from (t := w) (by omega) (by octal_omega)
    · apply local_step <;> octal_omega
    · exact at_zero_block hw

theorem R_succ {j : Nat} (hj : 1 ≤ j) : R (j+1) = R j + D := by
  octal_omega

private theorem next_low {j : Nat} (hj : 1 ≤ j) (hn : j ≤ N-2) :
    proposed (P+(R j+D)) = R j := by
  rw [← R_succ hj, at_low (j := j+1) (by omega) (by octal_omega),
      if_neg (by omega), Nat.add_sub_cancel]

private theorem low_source {n w : Nat} (hb : n/P = 2 ∨ n/P = 3)
    (diff : w = n%P ∨ (n/P = 3 ∧ w = n%P+D)) (e : proposed (P+(w+D)) = w) :
    Available game proposed n w := by
  apply step_from (t := P+(w+D)) (by octal_omega) (by octal_omega) _ e
  apply local_step <;> octal_omega

/-- At a heap of type Aⱼ the low exception P + Rⱼ₊₁ gives the value Rⱼ. -/
theorem A_residue {n j : Nat} (hb : n/P = 2 ∨ n/P = 3) (hr : n%P = R j)
    (hj : 1 ≤ j) (hn : j ≤ N-2) : Available game proposed n (R j) :=
  low_source hb (.inl hr.symm) (next_low hj hn)

private theorem ordinary_above {n w : Nat} (hb : n/P = 2 ∨ n/P = 3)
    (hd : D < n%P) (lo : n%P < w) (hi : w < P)
    (ne : ¬ (n/P = 3 ∧ w = n%P+D)) : Available game proposed n w := by
  apply step_from (t := w) (by omega) (by octal_omega)
  · apply local_step <;> octal_omega
  · exact at_zero_block hi

/-- In block 3 the residue w = Rⱼ + D cannot be reached in block 0. In this case
use the ordinary value at the last residue in block 2 or a low exception in
block 1. -/
theorem A_above {n j w : Nat} (hb : n/P = 2 ∨ n/P = 3) (hr : n%P = R j)
    (hj : 1 ≤ j) (hn : j ≤ N-2) (lo : R j < w) (hi : w < P) :
    Available game proposed n w := by
  by_cases edge : n/P = 3 ∧ w = n%P + D
  · have eq : w = R (j+1) := by rw [R_succ hj, ← hr]; exact edge.2
    by_cases last : j = N-2
    · have eq' : w = R (N-1) := by rw [eq, last]; rfl
      clear hr lo eq
      apply step_from (t := 2*P+w) (by octal_omega) (by octal_omega)
      · exact short_step (by octal_omega) (by octal_omega)
      · have pos : (2*P+w)%P = w := by octal_omega
        exact (at_last (n := 2*P+w) (by octal_omega) (pos.trans eq')).trans eq'.symm
    · apply low_source hb (.inr edge)
      rw [eq]
      exact next_low (by omega) (by omega)
  · have bd := slot_bounds (show slot (n%P) j from ⟨hj, by octal_omega, hr⟩)
    exact ordinary_above hb bd.1 (by omega) hi edge

private theorem same_block {n r v : Nat} (hb : n/P = 2 ∨ n/P = 3) (hr : r < n%P)
    (source : ∀ t, (t/P = 2 ∨ t/P = 3) → t%P = r → proposed t = v) :
    Available game proposed n v := by
  apply step_from (t := n-n%P+r) (by octal_omega) (by octal_omega)
  · exact short_step (by octal_omega) (by octal_omega)
  · exact source _ (by octal_omega) (by octal_omega)

theorem A_high {n j i : Nat} (hb : n/P = 2 ∨ n/P = 3) (hr : n%P = R j)
    (hj : 1 ≤ j) (hn : j ≤ N-2) (hi : i < j) : Available game proposed n (P+i) := by
  by_cases zero : i = 0
  · subst i
    have bd := slot_bounds (show slot (n%P) j from ⟨hj, by octal_omega, hr⟩)
    apply same_block (r := 0) hb (by omega)
    intro t ht e
    exact at_multiple e (by omega) (by omega)
  · have less : R i < R j := by
      rw [R_linear (show 0 < i by omega), R_linear hj]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) (by decide : 0 < D)) _
    apply same_block (r := R i) hb (by omega)
    intro t ht e
    exact at_A ht e (by omega) (by omega)

theorem A_below {n j w : Nat} (hb : n/P = 2 ∨ n/P = 3) (hr : n%P = R j)
    (hj : 1 ≤ j) (hn : j ≤ N-2) (hw : w < P+j) : Available game proposed n w := by
  by_cases small : w < P
  · rcases Nat.lt_trichotomy w (R j) with lt | eq | gt
    · exact later_below (by omega) (by octal_omega) (by omega)
    · rw [eq]
      exact A_residue hb hr hj hn
    · exact A_above hb hr hj hn gt small
  · rw [show w = P + (w-P) by omega]
    exact A_high hb hr hj hn (by omega)

end OctalGame.Direct
