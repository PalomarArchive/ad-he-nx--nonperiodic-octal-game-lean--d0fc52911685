module

public import OctalGame.Occurrence

@[expose] public section

/-! Splits with the main removals and the equations for their blocks. -/
namespace OctalGame.Direct

theorem size_pair {e : Nat} {d : Shift} {x y : Mark} (lo : 98 ≤ e)
    (ok : Form d.j d.c) (j : d.j = 0) (c : d.c = pairShift x y) :
    d.size e + x.1 + y.1 = e*P + (x.2 ^^^ y.2) := by
  have eq := shift_size_eq lo ok
  rw [c, j, show anchor 0 = 0 by rfl] at eq
  unfold pairShift at eq
  unfold P at *
  omega

theorem size_single {e : Nat} {d : Shift} {x : Mark} (lo : 98 ≤ e)
    (ok : Form d.j d.c) (j : d.j ≠ 0) (c : d.c = singleShift d.j x) :
    d.size e + x.1 + R d.j = e*P + (d.j ^^^ x.2) := by
  have eq := shift_size_eq lo ok
  rw [c, show anchor d.j = R d.j from if_neg j] at eq
  unfold singleShift at eq
  unfold P at *
  omega

theorem main_split {n : Nat} (hit : MainHit (n/P) (n%P)) : SplitValue n (n%P) := by
  obtain ⟨a,ha,fire⟩ := hit
  have hk : K (a.shift.size a.e) := .inl (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have ok := Shift.form (main_checked ha).1
  have lo := main_min a ha
  unfold Fires at fire
  cases eq : a.expected with
  | single x =>
    rw [eq] at fire
    obtain ⟨hr,b,f,hb,hf,blocks⟩ := fire
    obtain ⟨j,hx,c,_⟩ := single_spec ha eq
    have form := ok.2.2.resolve_left j
    obtain ⟨pt,et⟩ := small_heap hx hb
    obtain ⟨pu,eu⟩ := large_heap form.1 form.2.1 hf
    have sizes := size_single lo ok j c
    refine ⟨_,_,_,hk,pt,pu,?_,?_⟩
    · unfold P at *
      omega
    · rw [et,eu, Nat.xor_comm, high_pair_low (by have := form.2.1; octal_omega)
        (small_bounds (s := x.1) (h := x.2) hx).2]
      exact hr
  | pair x y =>
    rw [eq] at fire
    obtain ⟨hr,b,f,hb,hf,blocks⟩ := fire
    obtain ⟨j,hx,hy,c,_⟩ := pair_spec ha eq
    obtain ⟨pt,et⟩ := small_heap hx hb
    obtain ⟨pu,eu⟩ := small_heap hy hf
    have sizes := size_pair lo ok j c
    refine ⟨_,_,_,hk,pt,pu,?_,?_⟩
    · unfold P at *
      omega
    · rw [et,eu,high_pair_low (small_bounds (s := x.1) (h := x.2) hx).2
        (small_bounds (s := y.1) (h := y.2) hy).2]
      exact hr

theorem origin {k : Nat} (hk : K k) (notaux : k ∉ auxSizes) :
    ∃ e d, 98 ≤ e ∧ Form d.j d.c ∧ k = Shift.size d e ∧
      (d.free = true ∨ ∃ a ∈ mainMoves, a.shift = d ∧ a.e = e) := by
  rcases hk with main | aux | ⟨r,h,d,_,pick,eq⟩
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp main
    exact ⟨a.e,a.shift,main_min a ha, Shift.form (main_checked ha).1, rfl,
      .inr ⟨a,ha,rfl,rfl⟩⟩
  · exact False.elim (notaux aux)
  · have free : d.free = true := List.find?_some pick
    exact ⟨100,d,by decide, Shift.form ((Bool.and_eq_true _ _).mp free).1,eq,.inl free⟩

private theorem pair_main {n k i j h g : Nat} (hk : K k) (hn : n=k+i+j)
    (hr : n%P=h ^^^ g) (src : (i%P,h) ∈ small) (other : (j%P,g) ∈ small)
    (hi : proposed i = P+h) (hj : proposed j = P+g) : MainHit (n/P) (n%P) := by
  obtain ⟨si,hs⟩ := small_bounds src
  obtain ⟨sj,gs⟩ := small_bounds other
  have sr : n%P < N := by rw [hr]; exact Nat.xor_lt_two_pow (n := 20) hs gs
  have eq : (k + i%P + j%P)%P = n%P := by octal_omega
  have notaux := fun ha => no_auxiliary (.inl si) (.inl sj) sr ha eq
  obtain ⟨e,d,lo,ok,rfl,ori⟩ := origin hk notaux
  have align := size_alignment lo ok eq
  obtain ⟨zero,disp⟩ := align_two_small ok si sj sr align
  have c : d.c = pairShift (i%P,h) (j%P,g) := by rw [hr] at disp; exact disp
  have size := size_pair lo ok zero c
  have block : n/P = e+i/P+j/P := by
    change d.size e + i%P + j%P = e*P+(h ^^^ g) at size
    unfold P at *
    omega
  rcases ori with free | ⟨a,ha,rfl,rfl⟩
  · have test := ((Bool.and_eq_true _ _).mp free).2
    rw [if_pos zero] at test
    have ne := List.all_eq_true.mp (List.all_eq_true.mp test _ src) _ other
    exact False.elim (bne_iff_ne.mp ne c)
  · refine ⟨a,ha,?_⟩
    have pi := present_of_small src hi
    have pj := present_of_small other hj
    unfold Fires
    cases ex : a.expected with
    | single x => exact False.elim ((single_spec ha ex).1 zero)
    | pair x y =>
      have choices := (pair_spec ha ex).2.2.2.2 _ src _ other c
      rcases choices with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨hr,_,_,pi,pj,block⟩
      · exact ⟨hr.trans (Nat.xor_comm _ _),_,_,pj,pi,by omega⟩

private theorem single_main {n k i j h g : Nat} (hk : K k) (hn : n=k+i+j)
    (hr : n%P=h ^^^ g) (src : (i%P,h) ∈ small)
    (lo : 1 ≤ g) (hu : g ≤ N-2) (res : j%P = R g)
    (hi : proposed i = P+h) (hj : proposed j = P+g) : MainHit (n/P) (n%P) := by
  obtain ⟨si,hs⟩ := small_bounds src
  have sr : n%P < N := by rw [hr]; exact Nat.xor_lt_two_pow (n := 20) hs (by octal_omega)
  have eq : (k + R g + i%P)%P = n%P := by rw [← res]; octal_omega
  have notaux := fun ha => no_auxiliary (.inr (R_band lo hu).1) (.inl si) sr ha eq
  obtain ⟨e,d,le,ok,rfl,ori⟩ := origin hk notaux
  obtain ⟨same,disp⟩ := align_one_large ok lo hu si sr (size_alignment le ok eq)
  have nz : d.j ≠ 0 := by omega
  have c : d.c = singleShift d.j (i%P,h) := by
    rw [hr,Nat.xor_comm] at disp
    rw [same]
    exact disp
  have size := size_single le ok nz c
  have block : n/P = e+i/P+j/P := by
    change d.size e + i%P + R d.j = e*P+(d.j ^^^ h) at size
    rw [same, ← res, Nat.xor_comm] at size
    unfold P at *
    omega
  rcases ori with free | ⟨a,ha,rfl,rfl⟩
  · have test := ((Bool.and_eq_true _ _).mp free).2
    rw [if_neg nz] at test
    exact False.elim (bne_iff_ne.mp (List.all_eq_true.mp test _ src) c)
  · refine ⟨a,ha,?_⟩
    unfold Fires
    cases ex : a.expected with
    | single x =>
      have id := (single_spec ha ex).2.2.2 _ src c
      subst x
      exact ⟨by rw [same,hr]; exact Nat.xor_comm _ _,_,_,present_of_small src hi,
        present_of_A lo hu res hj,block⟩
    | pair x y => exact False.elim (nz (pair_spec ha ex).1)


theorem high_high_main {n k i j h g : Nat} (hk : K k) (hn : n=k+i+j)
    (hi : proposed i = P+h) (hj : proposed j = P+g)
    (hit : n%P = proposed i ^^^ proposed j) : MainHit (n/P) (n%P) := by
  have bi := proposed_bound i
  have bj := proposed_bound j
  have lh : h<N := by omega
  have lg : g<N := by omega
  rw [hi,hj,high_pair_low lh lg] at hit
  rcases donor_of_high hi with smalli | ⟨il,iu,ri⟩ <;>
    rcases donor_of_high hj with smallj | ⟨jl,ju,rj⟩
  · exact pair_main hk hn hit smalli smallj hi hj
  · exact single_main hk hn hit smalli jl ju rj hi hj
  · exact single_main hk (hn.trans (Nat.add_right_comm _ _ _)) (hit.trans (Nat.xor_comm _ _))
        smallj il iu ri hj hi
  · have eq : (k + R h + R g)%P=n%P := by rw [← ri, ← rj]; octal_omega
    have hr : n%P < N := by rw [hit]; exact Nat.xor_lt_two_pow (n := 20) lh lg
    have si := (R_band il iu).1
    have sj := (R_band jl ju).1
    exfalso
    rcases all_moves hk with aux | ⟨e,d,lo,hd,rfl⟩
    · exact no_auxiliary (.inr si) (.inr sj) hr aux eq
    · have ok := Shift.form hd
      exact no_two_large ok si sj hr (size_alignment lo ok eq)

private theorem both_low {n i j : Nat} (hit : n%P = proposed i ^^^ proposed j)
    (lo : proposed i < P) : proposed j < P := by
  have eq := congrArg (fun x => x/P) hit
  change n%P/P = (proposed i ^^^ proposed j)/P at eq
  rw [Nat.div_eq_of_lt (Nat.mod_lt n (by decide : 0 < P)),
    show (proposed i ^^^ proposed j)/P = proposed i / P ^^^ proposed j / P from
      Nat.xor_div_two_pow (n := 72), Nat.div_eq_of_lt lo, Nat.zero_xor] at eq
  octal_omega

/-- The first statement of Lemma 5, expressed by blocks. -/
theorem split_iff_main (n : Nat) : SplitValue n (n%P) ↔ MainHit (n/P) (n%P) := by
  refine ⟨?_, main_split⟩
  rintro ⟨k,i,j,hk,_,_,hn,hit⟩
  have hi : P ≤ proposed i := by
    apply Nat.le_of_not_gt
    intro low
    exact low_pair_excluded hk low (both_low hit low) (by rw [← hn]; exact hit)
  have hj : P ≤ proposed j := by
    apply Nat.le_of_not_gt
    intro low
    exact Nat.not_lt_of_ge hi (both_low (hit.trans (Nat.xor_comm _ _)) low)
  exact high_high_main (h := proposed i-P) (g := proposed j-P) hk hn (by omega) (by omega) hit

end OctalGame.Direct
