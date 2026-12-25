module

public import Std

/-! # Finite octal games

The low three bits of digit d k specify the allowed moves after removing
k counters. They permit zero, one or two nonempty heaps, respectively.
Two remaining heaps contribute the bitwise XOR of their nim-values.
-/

@[expose] public section

namespace OctalGame

/-- A move from a heap of size n to a position of nim-value v. -/
def DigitOptions (d g : Nat → Nat) (n v : Nat) : Prop :=
  (d n % 2 = 1 ∧ v = 0) ∨
  (∃ k t, d k / 2 % 2 = 1 ∧ 0 < t ∧ n = k+t ∧ v = g t) ∨
  (∃ k i j, d k / 4 % 2 = 1 ∧ 0 < i ∧ 0 < j ∧ n = k+i+j ∧ v = g i ^^^ g j)

/-- Finitely many nonzero digits, the mex recurrence, and failure of every
eventual period. The two conditions on options assert that g n is missing
and that every smaller natural number occurs. -/
def DigitCounterexample : Prop :=
  ∃ (d g : Nat → Nat) (M : Nat),
    d 0 = 0 ∧ (∀ k, d k < 8) ∧ (∀ k, M < k → d k = 0) ∧
    g 0 = 0 ∧
    (∀ n, 0 < n → ¬ DigitOptions d g n (g n) ∧
      ∀ v, v < g n → DigitOptions d g n v) ∧
    ¬ ∃ a p : Nat, 0 < p ∧ ∀ n, a ≤ n → g (n+p) = g n

/-- A finite octal game with zero initial digit has a nonperiodic nim-sequence. -/
theorem digit_counterexample : DigitCounterexample := by
  sorry

/-- Theorem 1. The same game has bounded nim-values and eventually periodic
losing positions. The indicated value on an arithmetic progression detects
exactly the powers of four. -/
theorem finite_octal_game :
  ∃ (d g : Nat → Nat) (M : Nat),
    d 0 = 0 ∧ (∀ k, d k < 8) ∧ (∀ k, M < k → d k = 0) ∧
    g 0 = 0 ∧
    (∀ n, 0 < n → ¬ DigitOptions d g n (g n) ∧
      ∀ v, v < g n → DigitOptions d g n v) ∧
    (∀ n, g n < 2^72 + 2^20) ∧
    (∀ n, 10 * 2^72 ≤ n → (g n = 0 ↔ 2^72 ∣ n)) ∧
    (∀ z, 0 < z →
      (g ((10000*z - 1000) * 2^72 + 1417) = 2^72 + 797 ↔ ∃ e : Nat, z = 4^e)) ∧
    ¬ ∃ a p : Nat, 0 < p ∧ ∀ n, a ≤ n → g (n+p) = g n := by
  sorry

end OctalGame
