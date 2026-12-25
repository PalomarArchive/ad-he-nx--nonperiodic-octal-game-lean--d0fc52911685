module

public import OctalGame.Core

@[expose] public section

/-!
The periodicity theorem of Guy and Smith, in the form that is used in §3 of
the companion paper.
-/

namespace OctalGame

/-- If g (t + p) = g t for all t with a ≤ t < n, and n is large enough, then the
moves from n + p have the same values as the moves from n. -/
theorem options_shift {G : Game} {g : Nat → Nat} {n a p : Nat}
    (ha : 0 < a) (hn : 2 * (a + p) + G.cutoff < n)
    (ih : ∀ t, t < n → a ≤ t → g (t + p) = g t) :
    Available G g (n + p) = Available G g n := by
  funext v
  apply propext
  constructor
  · rintro (⟨hw, _⟩ | ⟨k, t, hk, _, eq, ev⟩ | ⟨k, i, j, hk, hi, hj, eq, ev⟩)
    · have := G.finite (.inl hw)
      omega
    · have := G.finite (.inr (.inl hk))
      have := G.one_pos hk
      refine .inr (.inl ⟨k, t-p, hk, by omega, by omega, ?_⟩)
      rw [← ih (t-p) (by omega) (by omega), Nat.sub_add_cancel (by omega)]
      exact ev
    · have := G.finite (.inr (.inr hk))
      apply Or.inr
      apply Or.inr
      by_cases h : a + p ≤ i
      · refine ⟨k, i-p, j, hk, by omega, hj, by omega, ?_⟩
        rw [← ih (i-p) (by omega) (by omega), Nat.sub_add_cancel (by omega)]
        exact ev
      · refine ⟨k, i, j-p, hk, hi, by omega, by omega, ?_⟩
        rw [← ih (j-p) (by omega) (by omega), Nat.sub_add_cancel (by omega)]
        exact ev
  · rintro (⟨hw, _⟩ | ⟨k, t, hk, ht, eq, ev⟩ | ⟨k, i, j, hk, hi, hj, eq, ev⟩)
    · have := G.finite (.inl hw)
      omega
    · have := G.finite (.inr (.inl hk))
      have := G.one_pos hk
      refine .inr (.inl ⟨k, t+p, hk, by omega, by omega, ?_⟩)
      rwa [ih t (by omega) (by omega)]
    · have := G.finite (.inr (.inr hk))
      apply Or.inr
      apply Or.inr
      by_cases h : a ≤ i
      · refine ⟨k, i+p, j, hk, by omega, hj, by omega, ?_⟩
        rwa [ih i (by omega) h]
      · refine ⟨k, i, j+p, hk, hi, by omega, by omega, ?_⟩
        rwa [ih j (by omega) (by omega)]

def Window (G : Game) (a p : Nat) : Prop :=
  ∀ n, a ≤ n → n ≤ 2 * (a + p) + G.cutoff → nim G (n+p) = nim G n

theorem window_suffices {G : Game} {a p : Nat} (ha : 0 < a) (h : Window G a p) :
    ∀ n, a ≤ n → nim G (n+p) = nim G n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n ≤ 2 * (a + p) + G.cutoff
    · exact h n hn small
    · have step := nim_spec G (n+p)
      rw [options_shift (G := G) ha (by omega) ih] at step
      exact step.unique (nim_spec G n)

theorem periodic_iff_window (G : Game) :
    UltimatelyPeriodic (nim G) ↔ ∃ a p, 0 < a ∧ 0 < p ∧ Window G a p := by
  constructor
  · rintro ⟨a, p, hp, h⟩
    exact ⟨a+1, p, by omega, hp, fun n hn _ => h n (by omega)⟩
  · rintro ⟨a, p, ha, hp, h⟩
    exact ⟨a, p, hp, window_suffices ha h⟩

end OctalGame
