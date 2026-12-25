module

public import OctalGame.OpeningFacts

@[expose] public section

/-! For n in the opening, g*(n) is not the value of a move. -/

namespace OctalGame.Direct

theorem absent_ordinary {n : Nat} (hn : n ≤ 96*P) (he : proposed n = n%P) :
    ¬ Available game proposed n (n%P) := by
  intro hv
  rcases nonsplit_hit (early_options hn hv) with ⟨hr, lo, hi⟩ | ⟨hb, hm, hi⟩
  · have := at_multiple hr lo hi
    octal_omega
  · have := at_A hb hm.2.2 hm.1 hi
    have := hm.1
    octal_omega

private theorem same_residue {t n : Nat} (ht : t/P ≤ 96) (hn : n/P ≤ 96)
    (hi : P ≤ proposed n) (eq : proposed t = proposed n) : t%P = n%P := by
  rcases large_early ht (by omega) with ⟨v, e⟩ | ⟨v, e, u⟩ <;>
    rcases large_early hn hi with ⟨w, f⟩ | ⟨w, f, u'⟩
  · omega
  · omega
  · omega
  · have h : index (t%P) = index (n%P) := by omega
    exact e.2.2.trans ((congrArg R h).trans f.2.2.symm)

theorem absent_large {n : Nat} (hn : n ≤ 96*P) (hi : P ≤ proposed n) :
    ¬ Available game proposed n (proposed n) := by
  intro hv
  rcases early_options hn hv with ⟨_, e⟩ | ⟨t, _, ht, hk, eq⟩
  · octal_omega
  · have := same_residue (by octal_omega) (by octal_omega) hi eq
    exact hk.1 (by octal_omega)

theorem absent_first : ¬ Available game proposed (P+R 1) 0 := by
  intro hv
  rcases early_options (by decide : P + R 1 ≤ 96*P) hv with
    ⟨hw, _⟩ | ⟨t, pos, ht, _, eq⟩
  · exact hw.2.2.1 rfl
  · rcases low_cases (t := t) (by octal_omega) with normal | ex | ⟨j, hj, hj', e, _⟩
    · have h := at_multiple (n := t) (by omega) (by octal_omega) (by octal_omega)
      octal_omega
    · omega
    · rw [R_linear (show 0 < j by omega)] at e
      omega

theorem absent_shifted {j : Nat} (hj : 2 ≤ j) (hn : j < N) :
    ¬ Available game proposed (P+R j) (R (j-1)) := by
  intro hv
  have sm : slot (R (j-1)) (j-1) := ⟨by omega, by omega, rfl⟩
  have bd := slot_bounds sm
  rcases early_options (by octal_omega : P+R j ≤ 96*P) hv with
    ⟨_, hw⟩ | ⟨t, pos, ht, hk, eq⟩
  · omega
  · rcases low_cases (t := t) (by omega) with normal | ex | ⟨i, hi, hi', e, val⟩
    · have step : P+R j-t ≠ P+D := by
        rcases hk.2 with a | a | a
        · exact a.2.1
        · octal_omega
        · have := long_steps.2 _ a
          octal_omega
      have et : t = P + R (j-1) := by octal_omega
      rw [et, at_low (by omega) (by omega)] at eq
      split at eq <;> octal_omega
    · omega
    · octal_omega

theorem opening_absent {n : Nat} (hn : n ≤ 96*P) :
    ¬ Available game proposed n (proposed n) := by
  by_cases large : P ≤ proposed n
  · exact absent_large hn large
  rcases low_cases (Nat.lt_of_not_ge large) with normal | ⟨e, h⟩ | ⟨j, hj, hj', e, h⟩
  · rw [normal]
    exact absent_ordinary hn normal
  · rw [h, e]
    exact absent_first
  · rw [h, e]
    exact absent_shifted hj hj'

end OctalGame.Direct
