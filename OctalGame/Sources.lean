module

public import OctalGame.Finite

@[expose] public section

/-! The types of the two heaps when a split has the value P + v and v is a possible
label. -/
namespace OctalGame.Direct

def Donor (s h : Nat) : Prop :=
  (s,h) ∈ small ∨ (1 ≤ h ∧ h ≤ N-2 ∧ s = R h)

theorem donor_of_high {t h : Nat} (eq : proposed t = P+h) : Donor (t%P) h := by
  by_cases late : 10 ≤ t/P
  · have := (high_of_value late eq).mem
    exact .inl (List.mem_cons_of_mem _ this)
  · rcases large_early (t := t) (by omega) (by omega) with ⟨e,hr⟩ | ⟨e,mark,lo⟩
    · left
      rw [hr, show h = 0 by omega]
      exact List.mem_cons.mpr (.inl rfl)
    · right
      have hh : h = index (t%P) := by omega
      rw [hh]
      refine ⟨lo, ?_, mark.2.2⟩
      by_cases last : index (t%P) ≤ N-2
      · exact last
      · have hb : t/P ≤ 96 := by omega
        have nz := slot_bounds mark
        rw [at_block rfl rfl hb] at eq
        unfold opening at eq
        rw [if_neg (by omega)] at eq
        split at eq
        · split at eq <;> octal_omega
        · rw [if_neg (by omega)] at eq
          omega

theorem small_bounds {s h : Nat} (h₁ : (s,h) ∈ small) : s < N ∧ h < N := by
  rcases List.mem_cons.mp h₁ with e | e
  · cases e; decide
  · exact ⟨(table_shapes.2.2.2.1 _ e).2.1, (table_shapes.2.2.2.1 _ e).2.2.2⟩

theorem xor_inv {x y z : Nat} (e : x ^^^ y = z) : y = x ^^^ z := by
  rw [← e, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem high_pair_low {a b : Nat} (ha : a < N) (hb : b < N) :
    (P+a) ^^^ (P+b) = a ^^^ b := by
  exact (xor_inv (high_xor ha hb)).symm

theorem split_high_sources {i j v : Nat} (hv : v < N)
    (e : proposed i ^^^ proposed j = P+v) :
    ∃ t u h, t+u = i+j ∧ h < N ∧ Donor (t%P) h ∧
      (u%P = h ^^^ v ∨ u%P = R 1) := by
  have one : P ≤ proposed i ∨ P ≤ proposed j := by
    by_cases hi : proposed i < P
    · by_cases hj : proposed j < P
      · have lt : proposed i ^^^ proposed j < P := Nat.xor_lt_two_pow hi hj
        omega
      · omega
    · omega
  have orient : ∀ t u, t+u = i+j → P ≤ proposed t → proposed t ^^^ proposed u = P+v →
      ∃ x y h, x+y = i+j ∧ h < N ∧ Donor (x%P) h ∧
        (y%P = h ^^^ v ∨ y%P = R 1) := by
    intro t u sum lo xor
    let h := proposed t - P
    have bd := proposed_bound t
    have eq : proposed t = P+h := by unfold h; omega
    have hh : h < N := by omega
    have eu : proposed u = h ^^^ v := by
      rw [eq] at xor
      exact (xor_inv xor).trans (high_pair_low hh hv)
    have sm : proposed u < N := eu.symm ▸ (show h ^^^ v < N from Nat.xor_lt_two_pow (n := 20) hh hv)
    refine ⟨t, u, h, sum, hh, donor_of_high eq, ?_⟩
    rcases low_cases (t := u) (by octal_omega) with normal | ⟨first,_⟩ | ⟨l,hl,_,_,val⟩
    · exact .inl (normal.symm.trans eu)
    · exact .inr (by octal_omega)
    · have large : R 1 ≤ R (l-1) := by rw [R_linear (show 0 < l-1 by omega)]; omega
      have : N < R 1 := by decide
      omega
  rcases one with hi | hj
  · exact orient i j rfl hi e
  · exact orient j i (Nat.add_comm _ _) hj (by rw [Nat.xor_comm]; exact e)

theorem all_moves {k : Nat} (hk : K k) :
    k ∈ auxSizes ∨ ∃ e d, 98 ≤ e ∧ d.allowed = true ∧ k = Shift.size d e := by
  rcases hk with main | aux | ⟨r,h,d,_,pick,eq⟩
  · have counts : ∀ a ∈ mainMoves, 98 ≤ a.e := by decide +kernel
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp main
    exact .inr ⟨a.e, a.shift, counts a ha, (main_checked ha).1, rfl⟩
  · exact .inl aux
  · have free : d.free = true := List.find?_some pick
    exact .inr ⟨100,d,by decide, ((Bool.and_eq_true _ _).mp free).1,eq⟩

end OctalGame.Direct
