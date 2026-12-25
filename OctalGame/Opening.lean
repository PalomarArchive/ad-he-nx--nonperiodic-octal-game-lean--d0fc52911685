module

public import OctalGame.Missing
public import OctalGame.HighOptions

@[expose] public section

/-! Lemma 3 of the paper. -/
namespace OctalGame.Direct

theorem opening_below {n : Nat} (hn : n ≤ 96*P) (w : Nat) (hw : w < proposed n) :
    Available game proposed n w := by
  by_cases first : n < P
  · rw [at_zero_block first] at hw
    exact first_range (by omega) hw
  by_cases unit : n = P
  · subst n
    rw [at_multiple (n := P) (by decide) (by decide) (by decide)] at hw
    exact first_range (by omega) hw
  by_cases one : n/P = 1
  · exact block_one_below one (by octal_omega) hw
  have hb : 2 ≤ n/P := by octal_omega
  rw [at_block rfl rfl (by octal_omega : n/P ≤ 96)] at hw
  unfold opening at hw
  split at hw
  · next cond => exact Z_below cond.1 hb cond.2.2 hw
  · rw [if_neg (by omega)] at hw
    split at hw
    · next cond =>
      exact A_below cond.1 cond.2.1.2.2 cond.2.1.1 cond.2.2 hw
    · exact later_below hb hn hw

theorem opening_mex (n : Nat) (hn : n ≤ 96*P) :
    IsMex (Available game proposed n) (proposed n) :=
  ⟨opening_absent hn, opening_below hn⟩

/-- Up to 96P the nim-values of the game are given by g*. -/
theorem nim_through_96P (n : Nat) (hn : n ≤ 96*P) :
    nim game n = proposed n := nim_eq_through opening_mex n hn

/-- The recurrence after the opening, which is proved in Reduction.lean
(tail_of_splits). -/
def TailMex : Prop :=
  ∀ n, 96*P < n → IsMex (Available game proposed n) (proposed n)

theorem identify_of_tail (tail : TailMex) : nim game = proposed := by
  apply IsNim.identify
  intro n
  exact if h : n ≤ 96*P then opening_mex n h else tail n (by omega)

theorem refute_of_tail (tail : TailMex) : ¬ AllFiniteOctalPeriodic := by
  apply Direct.refute (G := game)
  rw [identify_of_tail tail]
  exact proposed_detects

end OctalGame.Direct
