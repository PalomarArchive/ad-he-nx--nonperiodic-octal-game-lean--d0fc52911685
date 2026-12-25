module

public import OctalGame.Counterexample
public import OctalGame.KernelPadding

@[expose] public section

/-!
The main theorems. The computation `paddingCheck` has the value true by the
results in Sieve, Fallback and KernelPadding.
-/

namespace OctalGame.Direct

theorem padding_complete : PaddingComplete := Certificate.complete

theorem padding_verified : paddingCheck = true := paddingCheck_iff.mpr padding_complete

theorem nim_eq_proposed : nim game = proposed :=
  identification_of_check padding_verified

theorem nim_bounded (n : Nat) : nim game n < P + N := by
  rw [nim_eq_proposed]
  exact proposed_bound n

theorem detects_powers (z : Nat) (hz : 0 < z) :
    nim game ((10000*z - 1000) * 2^72 + 1417) = 2^72 + 797 ↔
      ∃ e : Nat, z = 4^e := by
  rw [nim_eq_proposed]
  refine (proposed_detects z hz).trans ?_
  simp only [X, Nat.one_mul]

theorem zero_positions (n : Nat) (hn : 10*P ≤ n) : nim game n = 0 ↔ P ∣ n := by
  rw [nim_eq_proposed]
  exact zeros hn

theorem outcomes_periodic : UltimatelyPeriodic (fun n => nim game n ≠ 0) := by
  rw [nim_eq_proposed]
  exact proposed_outcome_periodic

theorem nim_not_periodic : ¬ UltimatelyPeriodic (nim game) := by
  rw [nim_eq_proposed]
  exact proposed_nonperiodic

end OctalGame.Direct

namespace OctalGame

/-- There is a finite octal game with d₀ = 0, bounded nim-values and ultimately
periodic outcomes whose nim-sequence is not ultimately periodic. -/
theorem counterexample :
    ∃ G : Game, ¬ G.K 0 ∧ (∀ n, nim G n < 2^72 + 2^20) ∧
      UltimatelyPeriodic (fun n => nim G n ≠ 0) ∧ ¬ UltimatelyPeriodic (nim G) :=
  ⟨Direct.game, Direct.no_zero_split, Direct.nim_bounded,
    Direct.outcomes_periodic, Direct.nim_not_periodic⟩

theorem not_all_finite_octal_periodic : ¬ AllFiniteOctalPeriodic :=
  Direct.negative_of_check Direct.padding_verified

end OctalGame
