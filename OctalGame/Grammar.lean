module

public import OctalGame.Core

@[expose] public section

/-!
The sets Xᵢ and the identities (2) of §2, which are due to Jeż.
-/

namespace OctalGame

abbrev Language := Nat → Prop

/-- Sums of two positive numbers, one from each set. -/
def Sumset (A B : Language) (n : Nat) : Prop :=
  ∃ x y, 0 < x ∧ 0 < y ∧ x + y = n ∧ A x ∧ B y

def X (i n : Nat) : Prop := ∃ e : Nat, n = i * 4 ^ e

theorem X_pos {i n : Nat} (hi : 0 < i) (h : X i n) : 0 < n := by
  obtain ⟨e, rfl⟩ := h
  exact Nat.mul_pos hi (Nat.pow_pos (by decide))

private theorem sum_X {i j n : Nat} (hi : 0 < i) (hj : 0 < j) :
    Sumset (X i) (X j) n ↔ ∃ a b : Nat, n = i * 4^a + j * 4^b := by
  constructor
  · rintro ⟨x, y, _, _, rfl, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨_, _, X_pos hi ⟨a, rfl⟩, X_pos hj ⟨b, rfl⟩, rfl, ⟨a, rfl⟩, ⟨b, rfl⟩⟩

/-- Compare the least base-four digits. For unequal exponents on the
left, the first nonzero digit is impossible on the right. When every
exponent is positive, divide both sides by four and repeat. -/
private theorem diagonal (a b c d : Nat)
    (h : 2 * 4^a + 2 * 4^b = 1 * 4^c + 3 * 4^d ∨
         3 * 4^a + 3 * 4^b = 1 * 4^c + 2 * 4^d) : a = b := by
  induction a generalizing b c d with
  | zero =>
    cases b with
    | zero => rfl
    | succ b =>
      have pb : 0 < 4^b := Nat.pow_pos (by decide)
      cases c <;> cases d <;> simp only [Nat.pow_zero, Nat.pow_succ] at h <;> omega
  | succ a ih =>
    have pa : 0 < 4^a := Nat.pow_pos (by decide)
    cases b with
    | zero =>
      cases c <;> cases d <;> simp only [Nat.pow_zero, Nat.pow_succ] at h <;> omega
    | succ b =>
      cases c with
      | zero => cases d <;> simp only [Nat.pow_zero, Nat.pow_succ] at h <;> omega
      | succ c =>
        cases d with
        | zero => simp only [Nat.pow_zero, Nat.pow_succ] at h; omega
        | succ d =>
          apply congrArg Nat.succ
          apply ih b c d
          simp only [Nat.pow_succ] at h
          omega

/-- The factor 6 in row 3 is handled by dividing both sides by two. -/
private theorem diagonal_six (a b c d : Nat)
    (h : 6 * 4^a + 6 * 4^b = 1 * 4^c + 2 * 4^d) : a = b := by
  cases c with
  | zero => rw [Nat.pow_zero] at h; omega
  | succ c =>
    rw [Nat.pow_succ] at h
    exact diagonal a b d c (.inr (by omega))

theorem row1 (n : Nat) :
    X 1 n ↔ (Sumset (X 2) (X 2) n ∨ n = 1) ∧
            (Sumset (X 1) (X 3) n ∨ n = 1) := by
  rw [sum_X (by decide) (by decide), sum_X (by decide) (by decide)]
  constructor
  · rintro ⟨e, rfl⟩
    cases e with
    | zero => exact ⟨.inr rfl, .inr rfl⟩
    | succ e =>
      rw [Nat.pow_succ]
      exact ⟨.inl ⟨e, e, by omega⟩, .inl ⟨e, e, by omega⟩⟩
  · rintro ⟨⟨a, b, h⟩ | h, ⟨c, d, k⟩ | k⟩
    · have := diagonal a b c d (.inl (h.symm.trans k))
      subst b
      exact ⟨a+1, by rw [Nat.pow_succ]; omega⟩
    all_goals exact ⟨0, by first | exact h | exact k⟩

theorem row2 (n : Nat) :
    X 2 n ↔ (Sumset (X 6) (X 2) n ∨ n = 2) ∧
            (Sumset (X 1) (X 1) n ∨ n = 2) := by
  rw [sum_X (by decide) (by decide), sum_X (by decide) (by decide)]
  constructor
  · rintro ⟨e, rfl⟩
    cases e with
    | zero => exact ⟨.inr rfl, .inr rfl⟩
    | succ e =>
      refine ⟨.inl ⟨e, e, by rw [Nat.pow_succ]; omega⟩, .inl ⟨e+1, e+1, by omega⟩⟩
  · rintro ⟨⟨a, b, h⟩ | h, ⟨c, d, k⟩ | k⟩
    · have pa : 0 < 4^a := Nat.pow_pos (by decide)
      cases c with
      | zero => cases d <;> simp only [Nat.pow_zero, Nat.pow_succ] at k <;> omega
      | succ c =>
        cases d with
        | zero => simp only [Nat.pow_zero, Nat.pow_succ] at k; omega
        | succ d =>
          simp only [Nat.pow_succ] at k
          have := diagonal c d b a (.inl (by omega))
          subst d
          exact ⟨c+1, by rw [Nat.pow_succ]; omega⟩
    all_goals exact ⟨0, by first | exact h | exact k⟩

theorem row3 (n : Nat) :
    X 3 n ↔ (Sumset (X 6) (X 6) n ∨ n = 3) ∧
            (Sumset (X 1) (X 2) n ∨ n = 3) := by
  rw [sum_X (by decide) (by decide), sum_X (by decide) (by decide)]
  constructor
  · rintro ⟨e, rfl⟩
    cases e with
    | zero => exact ⟨.inr rfl, .inr rfl⟩
    | succ e =>
      exact ⟨.inl ⟨e, e, by rw [Nat.pow_succ]; omega⟩, .inl ⟨e+1, e+1, by omega⟩⟩
  · rintro ⟨⟨a, b, h⟩ | h, ⟨c, d, k⟩ | k⟩
    · have := diagonal_six a b c d (h.symm.trans k)
      subst b
      exact ⟨a+1, by rw [Nat.pow_succ]; omega⟩
    all_goals exact ⟨0, by first | exact h | exact k⟩

theorem row6 (n : Nat) :
    X 6 n ↔ Sumset (X 3) (X 3) n ∧ Sumset (X 1) (X 2) n := by
  rw [sum_X (by decide) (by decide), sum_X (by decide) (by decide)]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨⟨e, e, by omega⟩, ⟨e+1, e, by rw [Nat.pow_succ]; omega⟩⟩
  · rintro ⟨⟨a, b, h⟩, ⟨c, d, k⟩⟩
    have := diagonal a b c d (.inr (h.symm.trans k))
    subst b
    exact ⟨a, by omega⟩

end OctalGame
