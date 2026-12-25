module

public import OctalGame.LowPairs

@[expose] public section

/-! The blocks in which the types in the matches occur. -/
namespace OctalGame.Direct

def Present (b : Nat) (x : Mark) : Prop :=
  (x = (0,0) ∧ 1 ≤ b ∧ b ≤ 9) ∨ High b x.1 x.2

theorem present_zero {b : Nat} : Present b (0,0) ↔ 1 ≤ b ∧ b ≤ 9 := by
  constructor
  · rintro (⟨_,h⟩ | h)
    · exact h
    · exact False.elim (Nat.lt_irrefl 0 h.bounds.1)
  · exact fun h => .inl ⟨rfl,h⟩

theorem present_of_small {t h : Nat} (mem : (t%P,h) ∈ small)
    (eq : proposed t = P+h) : Present (t/P) (t%P,h) := by
  by_cases late : 10 ≤ t/P
  · exact .inr (high_of_value late eq)
  have bd := (small_bounds mem).1
  have un : ¬ marked (t%P) := by
    intro ht
    have := slot_bounds ht
    octal_omega
  rw [at_block rfl rfl (by omega)] at eq
  unfold opening at eq
  split at eq
  · next cond =>
    left
    exact ⟨by rw [cond.1, show h = 0 by omega], cond.2⟩
  · rw [if_neg (fun h => un h.2), if_neg (fun h => un h.2.1)] at eq
    octal_omega

theorem present_of_A {t h : Nat} (hl : 1 ≤ h) (hu : h ≤ N-2)
    (hr : t%P = R h) (eq : proposed t = P+h) : t/P = 2 ∨ t/P = 3 := by
  have bd := (R_band hl hu).2
  by_cases late : 10 ≤ t/P
  · have := (high_of_value late eq).bounds
    omega
  rw [at_block rfl rfl (by omega)] at eq
  unfold opening at eq
  rw [if_neg (by omega)] at eq
  split at eq
  · split at eq <;> octal_omega
  · split at eq
    · next cond => exact cond.1
    · omega

theorem small_heap {x : Mark} {b : Nat} (mem : x ∈ small) (hp : Present b x) :
    0 < b*P+x.1 ∧ proposed (b*P+x.1) = P+x.2 := by
  have hr : x.1 < N := (small_bounds (s := x.1) (h := x.2) mem).1
  have eb : (b*P+x.1)/P=b := by octal_omega
  have er : (b*P+x.1)%P=x.1 := by octal_omega
  rcases hp with ⟨z,l,u⟩ | high
  · subst x
    exact ⟨by octal_omega, at_multiple er (by omega) (by omega)⟩
  · have := high.start
    exact ⟨by octal_omega, at_high (by rw [er,eb]; exact high)⟩

theorem large_heap {i b : Nat} (l : 2 ≤ i) (u : i ≤ N-2) (hb : b=2 ∨ b=3) :
    0 < b*P+R i ∧ proposed (b*P+R i) = P+i := by
  have bd := (R_band (i := i) (by omega) u).2
  have eb : (b*P+R i)/P=b := by unfold P at *; omega
  have er : (b*P+R i)%P=R i := by unfold P at *; omega
  exact ⟨by unfold P at *; omega, at_A (by omega) er (by omega) u⟩

/-- The equations for the blocks and the residue when the two heaps have the types
in the match of a main removal. The heaps may come in either order. -/
def Fires (b r : Nat) (a : Main) : Prop :=
  match a.expected with
  | .single x =>
    r = a.shift.j ^^^ x.2 ∧
    ∃ c f, Present c x ∧ (f=2 ∨ f=3) ∧ b = a.e + c + f
  | .pair x y =>
    r = x.2 ^^^ y.2 ∧
    ∃ c f, Present c x ∧ Present f y ∧ b = a.e + c + f

def MainHit (b r : Nat) : Prop := ∃ a ∈ mainMoves, Fires b r a

theorem main_min : ∀ a ∈ mainMoves, 98 ≤ a.e := by decide +kernel

theorem pair_spec {a : Main} {x y : Mark} (ha : a ∈ mainMoves) (eq : a.expected = .pair x y) :
    a.shift.j = 0 ∧ x ∈ small ∧ y ∈ small ∧ a.shift.c = pairShift x y ∧
    ∀ u ∈ small, ∀ v ∈ small, a.shift.c = pairShift u v →
      (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  have h := (main_checked ha).2
  unfold Main.exactMatch at h
  rw [eq] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨j, hx, hy⟩, c⟩, all⟩ := h
  refine ⟨j,hx,hy,c,?_⟩
  intro u hu v hv e
  rcases all u hu v hv with (ne | p) | p
  · exact False.elim (ne e)
  · exact .inl p
  · exact .inr p

theorem single_spec {a : Main} {x : Mark} (ha : a ∈ mainMoves) (eq : a.expected = .single x) :
    a.shift.j ≠ 0 ∧ x ∈ small ∧ a.shift.c = singleShift a.shift.j x ∧
    ∀ y ∈ small, a.shift.c = singleShift a.shift.j y → x=y := by
  have h := (main_checked ha).2
  unfold Main.exactMatch at h
  rw [eq] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨j, hx⟩, c⟩, all⟩ := h
  exact ⟨j,hx,c,fun y hy e => (all y hy).resolve_left (fun ne => ne e)⟩

end OctalGame.Direct
