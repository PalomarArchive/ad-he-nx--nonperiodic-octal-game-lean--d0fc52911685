module

public import OctalGame.Separation

@[expose] public section

/-! The last statement of Lemma 5: if n has the residue r and (r, v) is in the set
H of the paper, then no split has the value P + v. -/
namespace OctalGame.Direct

theorem exclude_S {d : Shift} (hd : d.allowed = true) (hj : d.j = 0)
    {s h r v : Nat} (src : (s,h) ∈ small) (target : (r,v) ∈ live) :
    d.c ≠ (r:Int) - s - (h ^^^ v : Nat) := by
  have check := ((Bool.and_eq_true _ _).mp hd).2
  rw [if_pos hj] at check
  have ne := List.all_eq_true.mp (List.all_eq_true.mp check _ src) _ target
  exact bne_iff_ne.mp ne

theorem exclude_T {d : Shift} (hd : d.allowed = true) (hj : d.j ≠ 0)
    {r v : Nat} (target : (r,v) ∈ live) :
    d.c ≠ (r:Int) - (d.j ^^^ v : Nat) := by
  have check := ((Bool.and_eq_true _ _).mp hd).2
  rw [if_neg hj] at check
  exact bne_iff_ne.mp (List.all_eq_true.mp check _ target)

theorem no_designated_alignment {s h w r v : Nat} {d : Shift} (hd : d.allowed = true)
    (donor : Donor s h) (hh : h<N) (low : w = h ^^^ v ∨ w = R 1)
    (target : (r,v) ∈ live) (eq : Aligned d.j d.c s w r) : False := by
  have ok := Shift.form hd
  have hr : r < N := (table_shapes.2.2.2.1 _ target).2.1
  have hv : v < N := (table_shapes.2.2.2.1 _ target).2.2.2
  have bit : h ^^^ v < N := Nat.xor_lt_two_pow (n := 20) hh hv
  rcases donor with src | ⟨hl,hu,rfl⟩
  · have hs := (small_bounds src).1
    rcases low with rfl | rfl
    · obtain ⟨z,c⟩ := align_two_small ok hs bit hr eq
      exact exclude_S hd z src target c
    · have flip : Aligned d.j d.c (R 1) s r := by
        unfold Aligned at eq ⊢
        rw [Int.add_right_comm]
        exact eq
      have one := (align_one_large ok (by decide) (by decide) hs hr flip).1
      have := ok.2.2
      omega
  · rcases low with rfl | rfl
    · have ⟨same,c⟩ := align_one_large ok hl hu bit hr eq
      apply exclude_T hd (by omega) target
      rw [same]
      exact c
    · exact no_two_large ok (R_band hl hu).1 (R_band (i := 1) (by decide) (by decide)).1 hr eq

theorem no_designated_split {n v : Nat} (target : (n%P,v) ∈ live) :
    ¬ SplitValue n (P+v) := by
  rintro ⟨k,i,j,hk,_,_,hn,hx⟩
  have hv : v < N := (table_shapes.2.2.2.1 _ target).2.2.2
  obtain ⟨t,u,h,sum,hh,donor,low⟩ := split_high_sources hv hx.symm
  have eq : (k + t%P + u%P)%P = n%P := by octal_omega
  rcases all_moves hk with aux | ⟨e,d,lo,hd,rfl⟩
  · have src : t%P < N ∨ Mid (t%P) := by
      rcases donor with src | ⟨l,g,eq⟩
      · exact .inl (small_bounds src).1
      · rw [eq]
        exact .inr (R_band l g).1
    have comp : u%P < N ∨ Mid (u%P) := by
      rcases low with he | he
      · rw [he]
        exact .inl (Nat.xor_lt_two_pow (n := 20) hh hv)
      · rw [he]
        exact .inr (R_band (by decide) (by decide)).1
    exact no_auxiliary src comp (table_shapes.2.2.2.1 _ target).2.1 aux eq
  · exact no_designated_alignment hd donor hh low target
      (size_alignment lo (Shift.form hd) eq)

theorem split_avoids : SplitAvoids :=
  fun _ _ high => no_designated_split high.mem

theorem refute_of_hits (pad : PaddingComplete) (hits : SplitHits) :
    ¬ AllFiniteOctalPeriodic := refute_of_splits pad hits split_avoids

end OctalGame.Direct
