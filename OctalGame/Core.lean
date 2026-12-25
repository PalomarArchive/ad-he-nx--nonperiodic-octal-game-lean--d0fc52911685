module

public import Std

@[expose] public section

/-!
Finite octal games and the recurrence for the nim-values of single heaps.
The sets W, V and K contain the removals that leave no heap, one heap and
two heaps. They have the weights 1, 2 and 4 in the digits. A split that
removes no counters is allowed here, but the game of the paper has none.
-/

namespace OctalGame

/-- A finite octal game. No removal is larger than the cutoff. -/
structure Game where
  W : Nat → Prop
  V : Nat → Prop
  K : Nat → Prop
  cutoff : Nat
  whole_pos : ∀ {k}, W k → 0 < k
  one_pos : ∀ {k}, V k → 0 < k
  finite : ∀ {k}, W k ∨ V k ∨ K k → k ≤ cutoff

/-- v is the value of a move from a heap of size n, when the smaller heaps have
the values given by g. Sums are used instead of differences, because the
subtraction of natural numbers is cut off at zero. -/
def Available (G : Game) (g : Nat → Nat) (n v : Nat) : Prop :=
  (G.W n ∧ v = 0) ∨
  (∃ k t, G.V k ∧ 0 < t ∧ n = k + t ∧ v = g t) ∨
  (∃ k i j, G.K k ∧ 0 < i ∧ 0 < j ∧ n = k + i + j ∧ v = g i ^^^ g j)

def IsMex (S : Nat → Prop) (x : Nat) : Prop :=
  ¬ S x ∧ ∀ y, y < x → S y

theorem IsMex.unique {S : Nat → Prop} {x y : Nat}
    (hx : IsMex S x) (hy : IsMex S y) : x = y := by
  have h₁ : ¬ x < y := fun h => hx.1 (hy.2 x h)
  have h₂ : ¬ y < x := fun h => hy.1 (hx.2 y h)
  omega

theorem exists_mex {S : Nat → Prop} {b : Nat} (missing : ¬ S b) :
    ∃ x, IsMex S x := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h : ∀ y, y < b → S y
    · exact ⟨b, missing, h⟩
    · apply Classical.byContradiction
      intro hx
      exact h (fun y hy => Classical.byContradiction (fun hn => hx (ih y hy hn)))

private theorem finite_bound (g : Nat → Nat) (n : Nat) :
    ∃ m, ∀ i, i < n → g i < 2 ^ m := by
  induction n with
  | zero => exact ⟨0, by omega⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨max m (g n), fun i hi => ?_⟩
    by_cases e : i = n
    · subst i
      exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
    · exact Nat.lt_of_lt_of_le (hm i (by omega))
        (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))

theorem step_exists (G : Game) (g : Nat → Nat) (n : Nat) :
    ∃ x, IsMex (Available G g n) x := by
  obtain ⟨m, hm⟩ := finite_bound g n
  apply exists_mex (b := 2 ^ m)
  intro h
  rcases h with ⟨_, e⟩ | ⟨k, t, hk, _, eq, e⟩ | ⟨k, i, j, _, hi, hj, eq, e⟩
  · have := Nat.pow_pos (a := 2) (n := m) (by decide)
    omega
  · have := G.one_pos hk
    exact (Nat.ne_of_lt (hm t (by omega))) e.symm
  · exact (Nat.ne_of_lt (Nat.xor_lt_two_pow (hm i (by omega)) (hm j (by omega)))) e.symm

theorem available_congr {G : Game} {g f : Nat → Nat} {n : Nat}
    (h : ∀ t, t < n → g t = f t) : Available G g n = Available G f n := by
  suffices lift : ∀ (u v : Nat → Nat), (∀ t, t < n → u t = v t) →
      ∀ x, Available G u n x → Available G v n x from
    funext fun x => propext ⟨lift g f h x, lift f g (fun t ht => (h t ht).symm) x⟩
  intro u v huv x hx
  rcases hx with hw | ⟨k, t, hk, ht, eq, e⟩ | ⟨k, i, j, hk, hi, hj, eq, e⟩
  · exact .inl hw
  · have := G.one_pos hk
    exact .inr (.inl ⟨k, t, hk, ht, eq, e.trans (huv t (by omega))⟩)
  · rw [huv i (by omega), huv j (by omega)] at e
    exact .inr (.inr ⟨k, i, j, hk, hi, hj, eq, e⟩)

def IsNim (G : Game) (g : Nat → Nat) : Prop :=
  ∀ n, IsMex (Available G g n) (g n)

/-- The nim-value of a heap of size n, defined by recursion on n. -/
noncomputable def nim (G : Game) (n : Nat) : Nat :=
  Classical.choose (step_exists G (fun t => if _h : t < n then nim G t else 0) n)
termination_by n

theorem nim_spec (G : Game) : IsNim G (nim G) := by
  intro n
  let f := fun t => if t < n then nim G t else 0
  have h : Available G f n = Available G (nim G) n :=
    available_congr (fun t ht => by simp [f, ht])
  have spec := Classical.choose_spec (step_exists G f n)
  have eq : nim G n = Classical.choose (step_exists G f n) := by
    conv => lhs; rw [nim]
  rw [← h, eq]
  exact spec

@[simp] theorem nim_zero (G : Game) : nim G 0 = 0 := by
  apply (nim_spec G 0).unique
  constructor
  · rintro (⟨h, _⟩ | ⟨k, t, _, ht, e, _⟩ | ⟨k, i, j, _, hi, hj, e, _⟩)
    · exact Nat.not_lt_zero _ (G.whole_pos h)
    · omega
    · omega
  · omega

/-- If g satisfies the recurrence up to b, then it gives the nim-values up to b. -/
theorem nim_eq_through {G : Game} {g : Nat → Nat} {b : Nat}
    (h : ∀ n, n ≤ b → IsMex (Available G g n) (g n)) :
    ∀ n, n ≤ b → nim G n = g n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have e : Available G (nim G) n = Available G g n :=
      available_congr (fun t ht => ih t ht (by omega))
    have step := nim_spec G n
    rw [e] at step
    exact step.unique (h n hn)

theorem IsNim.identify {G : Game} {g : Nat → Nat} (h : IsNim G g) :
    nim G = g := by
  funext n
  exact nim_eq_through (b := n) (fun t _ => h t) n (Nat.le_refl n)

def UltimatelyPeriodic {α : Sort _} (g : Nat → α) : Prop :=
  ∃ a p : Nat, 0 < p ∧ ∀ n, a ≤ n → g (n + p) = g n

/-- The statement that every finite octal game has an ultimately periodic
nim-sequence. -/
def AllFiniteOctalPeriodic : Prop := ∀ G : Game, UltimatelyPeriodic (nim G)

end OctalGame
