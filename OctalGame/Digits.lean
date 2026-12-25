module

public import OctalGame.Counterexample

@[expose] public section

/-! The counterexample in terms of the digits dₖ instead of the sets W, V and K. -/

namespace OctalGame

open Classical in
noncomputable def digit (G : Game) (k : Nat) : Nat :=
  (if G.W k then 1 else 0) + (if G.V k then 2 else 0) + (if G.K k then 4 else 0)

theorem digit_spec (G : Game) (k : Nat) :
    digit G k < 8 ∧
    (digit G k % 2 = 1 ↔ G.W k) ∧
    (digit G k / 2 % 2 = 1 ↔ G.V k) ∧
    (digit G k / 4 % 2 = 1 ↔ G.K k) := by
  by_cases w : G.W k <;> by_cases v : G.V k <;> by_cases s : G.K k <;>
    simp [digit,w,v,s]

theorem digit_zero {G : Game} {k : Nat} (h : ¬ (G.W k ∨ G.V k ∨ G.K k)) :
    digit G k = 0 := by
  have w : ¬ G.W k := fun hw => h (.inl hw)
  have v : ¬ G.V k := fun hv => h (.inr (.inl hv))
  have s : ¬ G.K k := fun hs => h (.inr (.inr hs))
  simp [digit,w,v,s]

def DigitOptions (d g : Nat → Nat) (n v : Nat) : Prop :=
  (d n % 2 = 1 ∧ v = 0) ∨
  (∃ k t, d k / 2 % 2 = 1 ∧ 0 < t ∧ n = k+t ∧ v = g t) ∨
  (∃ k i j, d k / 4 % 2 = 1 ∧ 0 < i ∧ 0 < j ∧ n = k+i+j ∧ v = g i ^^^ g j)

theorem digit_options (G : Game) (g : Nat → Nat) (n : Nat) :
    DigitOptions (digit G) g n = Available G g n := by
  funext v
  apply propext
  simp only [DigitOptions, Available, (digit_spec G _).2.1, (digit_spec G _).2.2.1,
    (digit_spec G _).2.2.2]

/-- The statement written out in full, without the definitions of Game, nim and
UltimatelyPeriodic. All digits after d M are zero. -/
def DigitCounterexample : Prop :=
  ∃ (d g : Nat → Nat) (M : Nat),
    d 0 = 0 ∧ (∀ k, d k < 8) ∧ (∀ k, M < k → d k = 0) ∧
    g 0 = 0 ∧
    (∀ n, 0 < n → ¬ DigitOptions d g n (g n) ∧
      ∀ v, v < g n → DigitOptions d g n v) ∧
    ¬ ∃ a p : Nat, 0 < p ∧ ∀ n, a ≤ n → g (n+p) = g n

theorem digits_of_check (verified : Direct.paddingCheck = true) : DigitCounterexample := by
  let G := Direct.game
  refine ⟨digit G, nim G, G.cutoff, digit_zero ?_, fun k => (digit_spec G k).1,
    fun k hk => digit_zero (fun h => Nat.not_le_of_lt hk (G.finite h)),
    nim_zero G, ?_, ?_⟩
  · rintro (w | v | s)
    · exact Nat.lt_irrefl _ (G.whole_pos w)
    · exact Nat.lt_irrefl _ (G.one_pos v)
    · exact Direct.no_zero_split s
  · intro n _
    rw [digit_options]
    exact nim_spec G n
  · change ¬ UltimatelyPeriodic (nim Direct.game)
    rw [Direct.identification_of_check verified]
    exact Direct.proposed_nonperiodic

end OctalGame
