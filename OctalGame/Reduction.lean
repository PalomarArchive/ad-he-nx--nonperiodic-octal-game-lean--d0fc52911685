module

public import OctalGame.Opening
public import OctalGame.Matches
public import OctalGame.Subtraction
public import OctalGame.Padding
public import OctalGame.Period

@[expose] public section

/-! The recurrence after the opening, derived from three statements about splits. -/
namespace OctalGame.Direct

/-- After the opening a split hits the residue exactly when g*(n) is high. -/
def SplitHits : Prop :=
  ∀ n, 96*P < n → (SplitValue n (n%P) ↔ ∃ v, High (n/P) (n%P) v)

/-- If g*(n) is high, then no split has this value. Lemma 5 of the paper says a
little more, but this is enough. -/
def SplitAvoids : Prop :=
  ∀ n v, High (n/P) (n%P) v → ¬ SplitValue n (P+v)

theorem high_absent (avoid : SplitAvoids) {n v : Nat} (high : High (n/P) (n%P) v) :
    ¬ Available game proposed n (P+v) := by
  rintro (⟨_, e⟩ | ⟨k, t, hk, _, eq, ev⟩ | split)
  · octal_omega
  · have := game.one_pos hk
    exact no_self_subtraction high (t := t) (by omega)
      (by rw [show n-t = k by omega]; exact hk) ev.symm
  · exact avoid n v high split

theorem high_below (pad : PaddingComplete) {n v : Nat} (high : High (n/P) (n%P) v)
    (hit : SplitValue n (n%P)) (w : Nat) (hw : w < P+v) :
    Available game proposed n w := by
  by_cases small : w < P
  · by_cases eq : w = n%P
    · rw [eq]
      exact .inr (.inr hit)
    · have := high.start
      exact late_small (by octal_omega) small eq
  · have lt : w-P < v := by omega
    rw [show w = P + (w-P) by omega]
    by_cases mem : (n%P,w-P) ∈ live
    · exact smaller_designated high mem lt
    · exact intervening pad high ⟨⟨v, high.mem, lt⟩, mem⟩

theorem tail_of_splits (pad : PaddingComplete) (hits : SplitHits) (avoid : SplitAvoids) :
    TailMex := by
  intro n hn
  by_cases ex : ∃ v, High (n/P) (n%P) v
  · obtain ⟨v, hv⟩ := ex
    rw [at_high hv]
    exact ⟨high_absent avoid hv, high_below pad hv ((hits n hn).mpr ⟨v,hv⟩)⟩
  · have normal : proposed n = n%P :=
      Classical.byContradiction fun h => ex (exception_after (by octal_omega) h)
    rw [normal]
    constructor
    · intro opt
      exact ex ((hits n hn).mp ((hit_iff_split hn).mp opt))
    · intro w hw
      exact late_small hn (Nat.lt_trans hw (Nat.mod_lt n (by decide))) (Nat.ne_of_lt hw)

/-- The three assumptions are proved in KernelPadding, Counterexample and
Avoidance. -/
theorem refute_of_splits (pad : PaddingComplete) (hits : SplitHits) (avoid : SplitAvoids) :
    ¬ AllFiniteOctalPeriodic :=
  refute_of_tail (tail_of_splits pad hits avoid)

theorem properties_of_splits (pad : PaddingComplete) (hits : SplitHits) (avoid : SplitAvoids) :
    (∀ n, nim game n < P + N) ∧ Detects (nim game) ∧
    (∀ n, 10*P ≤ n → (nim game n = 0 ↔ P ∣ n)) ∧
    UltimatelyPeriodic (fun n => nim game n ≠ 0) ∧ ¬ UltimatelyPeriodic (nim game) := by
  rw [identify_of_tail (tail_of_splits pad hits avoid)]
  exact ⟨proposed_bound, proposed_detects, fun _ => zeros,
    proposed_outcome_periodic, proposed_nonperiodic⟩

end OctalGame.Direct
