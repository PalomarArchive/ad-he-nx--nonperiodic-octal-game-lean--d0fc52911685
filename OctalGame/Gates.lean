module

public import OctalGame.Grammar

@[expose] public section

/-! The twelve equations of the example in the companion paper, see example.json
in the directory Lean/reference. -/
namespace OctalGame

/-- Equations 1 to 8 are sums of two sets and equations 9 to 12 are the four
tests. They determine the twelve sets, and none of these contains 0. Only the
indices 1 to 12 are used. -/
structure Example12 (Y : Nat → Language) : Prop where
  s1 : Y 1 = Sumset (Y 10) (Y 10)
  s2 : Y 2 = Sumset (Y 9) (Y 11)
  s3 : Y 3 = Sumset (Y 12) (Y 10)
  s4 : Y 4 = Sumset (Y 9) (Y 9)
  s5 : Y 5 = Sumset (Y 12) (Y 12)
  s6 : Y 6 = Sumset (Y 9) (Y 10)
  s7 : Y 7 = Sumset (Y 11) (Y 11)
  s8 : Y 8 = Sumset (Y 9) (Y 10)
  t9  : ∀ n, Y 9 n ↔ (Y 1 n ∨ n = 1) ∧ (Y 2 n ∨ n = 1)
  t10 : ∀ n, Y 10 n ↔ (Y 3 n ∨ n = 2) ∧ (Y 4 n ∨ n = 2)
  t11 : ∀ n, Y 11 n ↔ (Y 5 n ∨ n = 3) ∧ (Y 6 n ∨ n = 3)
  t12 : ∀ n, Y 12 n ↔ Y 7 n ∧ Y 8 n

def gates : Nat → Language
  | 1 => Sumset (X 2) (X 2)
  | 2 => Sumset (X 1) (X 3)
  | 3 => Sumset (X 6) (X 2)
  | 4 => Sumset (X 1) (X 1)
  | 5 => Sumset (X 6) (X 6)
  | 6 => Sumset (X 1) (X 2)
  | 7 => Sumset (X 3) (X 3)
  | 8 => Sumset (X 1) (X 2)
  | 9 => X 1
  | 10 => X 2
  | 11 => X 3
  | 12 => X 6
  | _ => fun _ => False

theorem gates_solve : Example12 gates :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, row1, row2, row3, row6⟩

theorem sumset_congr_lt {A B C D : Language} {n : Nat}
    (h₁ : ∀ t, t < n → (A t ↔ C t)) (h₂ : ∀ t, t < n → (B t ↔ D t)) :
    Sumset A B n ↔ Sumset C D n := by
  constructor
  · rintro ⟨x, y, hx, hy, eq, u, v⟩
    exact ⟨x, y, hx, hy, eq, (h₁ x (by omega)).mp u, (h₂ y (by omega)).mp v⟩
  · rintro ⟨x, y, hx, hy, eq, u, v⟩
    exact ⟨x, y, hx, hy, eq, (h₁ x (by omega)).mpr u, (h₂ y (by omega)).mpr v⟩

theorem Example12.tests {Y : Nat → Language} (h : Example12 Y) (n : Nat) :
    (Y 9 n ↔ X 1 n) ∧ (Y 10 n ↔ X 2 n) ∧
    (Y 11 n ↔ X 3 n) ∧ (Y 12 n ↔ X 6 n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have u := fun t ht => (ih t ht).1
    have v := fun t ht => (ih t ht).2.1
    have w := fun t ht => (ih t ht).2.2.1
    have s := fun t ht => (ih t ht).2.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h.t9, row1, h.s1, h.s2, sumset_congr_lt v v, sumset_congr_lt u w]
    · rw [h.t10, row2, h.s3, h.s4, sumset_congr_lt s v, sumset_congr_lt u u]
    · rw [h.t11, row3, h.s5, h.s6, sumset_congr_lt s s, sumset_congr_lt u v]
    · rw [h.t12, row6, h.s7, h.s8, sumset_congr_lt w w, sumset_congr_lt u v]

/-- For every solution of the equations the output is the set of powers of four. -/
theorem Example12.output {Y : Nat → Language} (h : Example12 Y) (n : Nat) :
    Y 9 n ↔ ∃ e : Nat, n = 4^e := by
  rw [(h.tests n).1]
  simp [X]

end OctalGame
