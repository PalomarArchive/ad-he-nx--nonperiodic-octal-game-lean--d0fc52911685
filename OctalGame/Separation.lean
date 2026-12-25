module

public import OctalGame.Sources

@[expose] public section

/-! The estimates modulo B for the last statement of Lemma 5. -/
namespace OctalGame.Direct

def Mid (x : Nat) : Prop := B/4 ≤ x%B ∧ x%B < B/4+B/400

theorem R_band {i : Nat} (lo : 1 ≤ i) (hi : i ≤ N-2) :
    Mid (R i) ∧ 4*N < R i ∧ R i < P-4*N := by
  constructor
  · have eq : R i % B = B/4+(i-1)*L := by
      unfold R
      rw [Nat.add_assoc, Nat.mul_comm i B, Nat.mul_add_mod, Nat.mod_eq_of_lt]
      octal_omega
    unfold Mid
    rw [eq]
    octal_omega
  · octal_omega

theorem no_auxiliary {s w k r : Nat} (hs : s < N ∨ Mid s) (hw : w<N ∨ Mid w)
    (hr : r<N) (hk : k ∈ auxSizes) (eq : (k+s+w)%P=r) : False := by
  have e : (k%B+s%B+w%B)%B=r := by octal_omega
  have es : s%B<N ∨ Mid s := by rcases hs with h | h; exact .inl (by octal_omega); exact .inr h
  have ew : w%B<N ∨ Mid w := by rcases hw with h | h; exact .inl (by octal_omega); exact .inr h
  have ek : k%B=7*(B/8)-L ∨ k%B=B/4-L := by
    simp only [auxSizes,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl <;> decide
  clear hs hw hk eq
  unfold Mid at *
  octal_omega

def anchor (j : Nat) : Nat := if j = 0 then 0 else R j

def Form (j : Nat) (c : Int) : Prop :=
  -(N:Int) < c ∧ c < N ∧ (j = 0 ∨ (2 ≤ j ∧ j ≤ N-2 ∧ (j ≠ 2 ∨ c ≠ 0)))

theorem Shift.form {d : Shift} (hd : d.allowed = true) : Form d.j d.c := by
  have hr := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hd).1).1
  unfold Form
  exact of_decide_eq_true hr

theorem anchor_bounds {j : Nat} {c : Int} (ok : Form j c) :
    anchor j = 0 ∨ (Mid (anchor j) ∧ 4*N < anchor j ∧ anchor j < P-4*N) := by
  unfold anchor
  split
  · exact .inl rfl
  · rcases ok.2.2 with z | ⟨l,u,_⟩
    · contradiction
    · exact .inr (R_band (by omega) u)

def Aligned (j : Nat) (c : Int) (s w r : Nat) : Prop :=
  (c - anchor j + s + w - r) % (P:Int) = 0

theorem size_alignment {s w r e : Nat} {d : Shift} (lo : 98 ≤ e) (ok : Form d.j d.c)
    (he : (d.size e + s + w)%P=r) : Aligned d.j d.c s w r := by
  have bd := anchor_bounds ok
  have lower := ok.1
  have eq : (d.size e : Int) = e*(P:Int) + d.c - anchor d.j := by
    unfold Shift.size
    rw [Int.toNat_of_nonneg]
    · unfold anchor
      split <;> simp
    · have h : 0 ≤ e*(P:Int) + d.c - anchor d.j := by octal_omega
      unfold anchor at h
      split at h <;> split <;> first | contradiction | exact h
  unfold Aligned
  unfold P at eq he ⊢
  omega

theorem align_two_small {j s w r : Nat} {c : Int} (ok : Form j c)
    (hs : s < N) (hw : w < N) (hr : r < N) (eq : Aligned j c s w r) :
    j = 0 ∧ c = (r:Int) - s - w := by
  have ⟨l,u,form⟩ := ok
  unfold Aligned at eq
  rcases form with z | ⟨jl,ju,_⟩
  · rw [z, show anchor 0 = 0 by rfl] at eq
    octal_omega
  · have bd := (R_band (i := j) (by omega) ju).2
    rw [show anchor j = R j from if_neg (by omega)] at eq
    simp only [P,N,m] at *
    omega

theorem align_one_large {i j w r : Nat} {c : Int} (ok : Form j c)
    (lo : 1 ≤ i) (hi : i ≤ N-2) (hw : w<N) (hr : r<N)
    (eq : Aligned j c (R i) w r) : j = i ∧ c = (r:Int)-w := by
  have bi := (R_band lo hi).2
  obtain ⟨l,u,form⟩ := ok
  unfold Aligned at eq
  rcases form with z | ⟨jl,ju,_⟩
  · rw [z, show anchor 0 = 0 by rfl] at eq
    simp only [P,N,m] at *
    omega
  · have bj := (R_band (i := j) (by omega) ju).2
    rw [show anchor j = R j from if_neg (by omega)] at eq
    have e : c - R j + R i + w - r = 0 := by
      simp only [P,N,m] at *
      omega
    have same : j = i := by
      clear eq bi bj
      octal_omega
    rw [same] at e
    exact ⟨same, by omega⟩

theorem no_two_large {j s w r : Nat} {c : Int} (ok : Form j c)
    (hs : Mid s) (hw : Mid w) (hr : r < N) (eq : Aligned j c s w r) : False := by
  have ha : anchor j = 0 ∨ Mid (anchor j) := (anchor_bounds ok).imp_right And.left
  have lo := ok.1
  have hi := ok.2.1
  unfold Aligned at eq
  have e : (c-↑(anchor j%B)+↑(s%B)+↑(w%B)-r)%(B:Int)=0 := by octal_omega
  unfold Mid at *
  octal_omega

end OctalGame.Direct
