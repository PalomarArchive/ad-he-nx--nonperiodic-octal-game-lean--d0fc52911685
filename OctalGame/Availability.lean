module

public import OctalGame.Schedule

@[expose] public section

/-! Lemma 4 of the paper. The two exceptional steps use the removals (6). -/
namespace OctalGame.Direct

theorem aligned_xor {x w : Nat} (hx : x % 2^20 = 0) (hw : w < 2^20) :
    x ^^^ (x+w) = w := by
  have hd : (x+w)/2^20 = x/2^20 := by omega
  have hr : (x+w)%2^20 = w := by omega
  have quo : (x ^^^ (x+w))/2^20 = 0 := by rw [Nat.xor_div_two_pow, hd]; simp
  have rem : (x ^^^ (x+w))%2^20 = w := by rw [Nat.xor_mod_two_pow, hr, hx]; simp
  omega

theorem from_split {n k t u w : Nat} (hk : K k) (ht : 0 < t) (hu : 0 < u)
    (eq : n = k+t+u) (val : proposed t ^^^ proposed u = w) :
    Available game proposed n w :=
  .inr (.inr ⟨k, t, u, hk, ht, hu, eq, val.symm⟩)

private theorem auxiliary {n k t x w : Nat} (hk : k ∈ auxSizes)
    (ht : 0 < t) (hv : proposed t = x) (hx : x % 2^20 = 0)
    (hw : w < N) (big : N ≤ x) (lo : 10*P ≤ n-k-t) (hr : (n-k-t)%P = x+w) :
    Available game proposed n w := by
  apply from_split (k := k) (t := t) (u := n-k-t) (.inr (.inl hk)) ht
      (by octal_omega) (by octal_omega)
  rw [hv, ordinary_outside (by octal_omega) (by omega), hr]
  exact aligned_xor hx hw

/-- Shifting back by j whole blocks and forward by x stays in a late block.
Writing the quotient and remainder explicitly keeps the large constants out
of the arithmetic proof. -/
private theorem shifted_aux {n d k t x j w : Nat}
    (hq : 500 ≤ (n-d)/P) (hr : (n-d)%P = w) (hj : j ≤ 100)
    (hs : k + t + x = d + j * P) (hsmall : x+w < P) :
    10*P ≤ n-k-t ∧ (n-k-t)%P = x+w := by
  let q := (n-d)/P
  have large : 500 ≤ q := hq
  have he : w + P*q = n-d := hr ▸ Nat.mod_add_div (n-d) P
  have low : 10*P ≤ P*(q-j) := by
    rw [Nat.mul_comm 10]
    exact Nat.mul_le_mul_left P (by omega)
  have rearrange : n-k-t = x+w+P*(q-j) := by
    have pos : 0 < P := by decide
    have hpq : 0 < P * q := Nat.mul_pos pos (by omega)
    have bound := Nat.mul_le_mul_left P (show j ≤ q by omega)
    rw [Nat.mul_comm j P] at hs
    rw [Nat.mul_sub]
    omega
  rw [rearrange, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]
  exact ⟨by omega, rfl⟩

private theorem unusual_offset {n d w : Nat} (hn : 96*P < n)
    (lo : 0 < d) (hi : d < P) (hr : (n-d)%P = w)
    (bad : d = P-D ∨ d = P-R 1) : Available game proposed n w := by
  by_cases ordinary : proposed (n-d) = (n-d)%P
  · apply step_from (t := n-d) (by octal_omega) (by octal_omega) _ (ordinary.trans hr)
    rw [show n-(n-d) = d by octal_omega]
    exact short_step lo hi
  obtain ⟨v, high⟩ := exception_after (by octal_omega) ordinary
  have hlarge := high.start
  have hw : w < N := hr ▸ high.bounds.2.1
  rcases bad with rfl | rfl
  · have h := shifted_aux (k := 100*P-D-2*U) (t := U) (x := U) (j := 99)
      hlarge hr (by decide) (by decide) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hw U) (by decide))
    exact auxiliary (by decide) (by decide) (at_zero_block (by decide)) (by decide) hw
      (by decide) h.1 h.2
  · have e : proposed (P+R 2) = R 1 := at_low (by decide) (by decide)
    have h := shifted_aux (k := 100*P-D-3*R 1) (t := P+R 2) (x := R 1) (j := 100)
      hlarge hr (by decide) (by decide) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hw (R 1)) (by decide))
    exact auxiliary (by decide) (by decide) e (by decide) hw (by decide) h.1 h.2

private theorem long_source {n d w : Nat} (hn : 96*P < n)
    (lo : 0 < d) (hi : d < P) (hr : (n-d)%P = w)
    (good : ¬ (d = P-D ∨ d = P-R 1)) :
    Available game proposed n w := by
  by_cases first : proposed (n-d-30*P) = (n-d-30*P)%P
  · apply step_from (t := n-d-30*P) (by octal_omega) (by octal_omega)
    · exact ⟨by octal_omega, .inr (.inl ⟨.inl (by octal_omega), by octal_omega, by octal_omega⟩)⟩
    · rw [first]
      octal_omega
  have second : proposed (n-d-60*P) = (n-d-60*P)%P := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨v, hv⟩ := exception_after (by octal_omega) first
    obtain ⟨u, hu⟩ := exception_after (by octal_omega) ne
    rw [show (n-d-30*P)%P = (n-d-60*P)%P by octal_omega] at hv
    exact no_thirty hu hv (by octal_omega)
  apply step_from (t := n-d-60*P) (by octal_omega) (by octal_omega)
  · exact ⟨by octal_omega, .inr (.inl ⟨.inr (by octal_omega), by octal_omega, by octal_omega⟩)⟩
  · rw [second]
    octal_omega

/-- All values below P other than the residue are available. -/
theorem late_small {n w : Nat} (hn : 96*P < n) (hw : w < P) (hne : w ≠ n%P) :
    Available game proposed n w := by
  let d := if w < n%P then n%P-w else P+n%P-w
  have hd : 0 < d ∧ d < P ∧ (n-d)%P = w := by
    unfold d
    split <;> octal_omega
  by_cases bad : d = P-D ∨ d = P-R 1
  · exact unusual_offset hn hd.1 hd.2.1 hd.2.2 bad
  · exact long_source hn hd.1 hd.2.1 hd.2.2 bad

def SplitValue (n v : Nat) : Prop :=
  ∃ k i j, K k ∧ 0 < i ∧ 0 < j ∧ n = k+i+j ∧ v = proposed i ^^^ proposed j

/-- After the opening only splits can hit the residue. -/
theorem hit_iff_split {n : Nat} (hn : 96*P < n) :
    Available game proposed n (n%P) ↔ SplitValue n (n%P) := by
  constructor
  · rintro (whole | ⟨k, t, hk, ht, eq, ev⟩ | split)
    · exact False.elim (no_late_nonsplit_hit hn (.inl whole))
    · have := game.one_pos hk
      exact False.elim (no_late_nonsplit_hit hn (.inr ⟨t, ht, by omega,
        by rw [show n-t = k by omega]; exact hk, ev.symm⟩))
    · exact split
  · exact fun h => .inr (.inr h)

end OctalGame.Direct
