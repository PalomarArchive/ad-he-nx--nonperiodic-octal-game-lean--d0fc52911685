module

public import OctalGame.Avoidance

@[expose] public section

/-! A split into two heaps with values below P never hits the residue. The proof
uses parity and, for the shifted exceptions, the binary digits modulo B. -/
namespace OctalGame.Direct

theorem xor_add_carry (a b : Nat) : (a ^^^ b) + 2*(a &&& b) = a+b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases zero : a = 0
    · simp [zero]
    have half := ih (a/2) (by omega) (b/2)
    rw [← Nat.xor_div_two, ← Nat.and_div_two] at half
    have low : (a ^^^ b)%2 + 2*((a &&& b)%2) = a%2 + b%2 := by
      rw [show (a ^^^ b)%2 = a%2 ^^^ b%2 from Nat.xor_mod_two_pow (n := 1),
          show (a &&& b)%2 = a%2 &&& b%2 from Nat.and_mod_two_pow (n := 1)]
      rcases (show a%2=0 ∨ a%2=1 by omega) with x|x <;>
        rcases (show b%2=0 ∨ b%2=1 by omega) with y|y <;> rw [x,y] <;> decide
    omega

theorem carry_band {w : Nat} (mid : Mid w) (s : Nat) :
    (w &&& s)%B < B/400 ∨ (B/4 ≤ (w &&& s)%B ∧ (w &&& s)%B < B/4+B/400) := by
  have one : (w &&& s)%B ≤ w%B := by
    unfold B
    rw [Nat.and_mod_two_pow]
    exact Nat.and_le_left
  have two : (w &&& s)%B%(2^50) ≤ w%B%(2^50) := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2^50 ∣ B), Nat.mod_mod_of_dvd _ (by decide : 2^50 ∣ B),
        Nat.and_mod_two_pow]
    exact Nat.and_le_left
  unfold Mid at mid
  have small : w%B%(2^50) < B/400 := by octal_omega
  generalize (w &&& s)%B = x at *
  octal_omega

theorem shift_size_eq {d : Shift} {e : Nat} (lo : 98 ≤ e) (ok : Form d.j d.c) :
    (d.size e : Int) = e*(P:Int) + d.c - anchor d.j := by
  have bd := anchor_bounds ok
  have lower := ok.1
  unfold Shift.size
  rw [Int.toNat_of_nonneg]
  · unfold anchor
    split <;> simp
  · have h : 0 ≤ e*(P:Int) + d.c - anchor d.j := by octal_omega
    unfold anchor at h
    split at h <;> split <;> first | contradiction | exact h

theorem shift_carry_excluded {k a : Nat} (hk : K k)
    (band : a%B < B/400 ∨ (B/4 ≤ a%B ∧ a%B < B/4+B/400))
    (eq : (k+D+2*a)%P=0) : False := by
  have e : (k%B+L+2*(a%B))%B=0 := by octal_omega
  rcases all_moves hk with aux | ⟨z,d,lo,hd,rfl⟩
  · have ek : k%B=7*(B/8)-L ∨ k%B=B/4-L := by
      simp only [auxSizes,List.mem_cons,List.not_mem_nil,or_false] at aux
      rcases aux with rfl | rfl <;> decide
    octal_omega
  · have ok := Shift.form hd
    have form := shift_size_eq lo ok
    have bd := (anchor_bounds ok).imp_right And.left
    have lower := ok.1
    have upper := ok.2.1
    have modEq : (d.c - ↑(anchor d.j%B) + L + 2*↑(a%B)) % (B:Int) = 0 := by
      octal_omega
    clear e eq form
    unfold Mid at bd
    octal_omega

theorem shift_first_excluded {k : Nat} (hk : K k) (eq : (k+R 2+0)%P=0) : False := by
  rcases all_moves hk with aux | ⟨z,d,lo,hd,rfl⟩
  · exact no_auxiliary (.inr (R_band (i := 2) (by decide) (by decide)).1)
      (.inl (by decide)) (by decide) aux eq
  · have ok := Shift.form hd
    have hit := size_alignment lo ok eq
    obtain ⟨j,c⟩ := align_one_large ok (by decide) (by decide) (by decide) (by decide) hit
    have := ok.2.2
    omega

def Shifted (t : Nat) : Prop :=
  ∃ l, 2 ≤ l ∧ l < N ∧ t = P+R l ∧ proposed t = R (l-1)

theorem shifted_shape {t : Nat} (h : Shifted t) :
    t = P+proposed t+D ∧ Mid (proposed t) := by
  obtain ⟨l,hl,hu,et,eq⟩ := h
  rw [eq]
  exact ⟨by octal_omega, (R_band (by omega) (by omega)).1⟩

theorem shifted_pair {k t u : Nat} (hk : K k) (ht : Shifted t) (hu : proposed u < P)
    (hit : (k+t+u)%P = proposed t ^^^ proposed u) : False := by
  obtain ⟨et, mid⟩ := shifted_shape ht
  have carry := xor_add_carry (proposed t) (proposed u)
  rcases low_cases hu with normal | ⟨first,z⟩ | shifted
  · apply shift_carry_excluded hk (carry_band mid (proposed u))
    octal_omega
  · rw [z, Nat.xor_zero] at hit
    apply shift_first_excluded hk
    octal_omega
  · have eu := (shifted_shape (t := u) shifted).1
    have odd := (split_bounds hk).2.2
    octal_omega

theorem low_pair_excluded {k i j : Nat} (hk : K k) (hi : proposed i < P)
    (hj : proposed j < P) (hit : (k+i+j)%P = proposed i ^^^ proposed j) : False := by
  by_cases si : Shifted i
  · exact shifted_pair hk si hj hit
  by_cases sj : Shifted j
  · exact shifted_pair hk sj hi (by rw [Nat.add_right_comm, Nat.xor_comm]; exact hit)
  have parity : ∀ t, proposed t < P → ¬ Shifted t → proposed t % 2 = t % 2 := by
    intro t ht hs
    rcases low_cases ht with normal | first | shifted
    · octal_omega
    · octal_omega
    · exact False.elim (hs shifted)
  have pi := parity i hi si
  have pj := parity j hj sj
  have carry := xor_add_carry (proposed i) (proposed j)
  have odd := (split_bounds hk).2.2
  octal_omega

end OctalGame.Direct
