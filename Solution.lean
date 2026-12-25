module

public import OctalGame

@[expose] public section

namespace OctalGame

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
  let G := Direct.game
  refine ⟨digit G, nim G, G.cutoff, digit_zero ?_, fun k => (digit_spec G k).1,
    fun k hk => digit_zero (fun h => Nat.not_le_of_lt hk (G.finite h)),
    nim_zero G, ?_, Direct.nim_bounded, Direct.zero_positions,
    Direct.detects_powers, Direct.nim_not_periodic⟩
  · rintro (w | v | s)
    · exact Nat.lt_irrefl _ (G.whole_pos w)
    · exact Nat.lt_irrefl _ (G.one_pos v)
    · exact Direct.no_zero_split s
  · intro n _
    rw [digit_options]
    exact nim_spec G n

end OctalGame

/-! Axiom dependencies of the comparison targets. -/

#print axioms OctalGame.digit_counterexample
#print axioms OctalGame.finite_octal_game
