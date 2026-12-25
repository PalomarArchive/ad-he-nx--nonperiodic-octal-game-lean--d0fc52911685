module

public import OctalGame.Availability
public import OctalGame.Tests

@[expose] public section

/-!
Lemma 6, under the assumption that every request has a free candidate. The
proof works for each free candidate and not only for the first one.
-/

namespace OctalGame.Direct

def PaddingComplete : Prop :=
  ∀ r h, Request r h → ∃ d, padding r h = some d

theorem pad_data :
    (∀ x ∈ live, x.2 < 2^14 ∧ ((x.1 < 3*m ∧ x.2 < m) ∨ 256*m ≤ x.1)) ∧
    (∀ x ∈ controls, x.1 < N ∧ 4*m ≤ x.2 ∧ x.2 < 5*m) ∧
    (∀ w ∈ masks, w < m) := by decide +kernel

theorem Request.bounds {r h : Nat} (req : Request r h) :
    r < N ∧ h < 2^14 ∧ (r < 256*m → h < m) := by
  obtain ⟨v, mem, lt⟩ := req.1
  have hh : v < 2^14 ∧ ((r < 3*m ∧ v < m) ∨ 256*m ≤ r) := pad_data.1 _ mem
  exact ⟨(table_shapes.2.2.2.1 _ mem).2.1, by omega, by omega⟩

theorem ordinary_gap {n : Nat} (hn : 10 ≤ n/P)
    (lo : 3*m ≤ n%P) (hi : n%P < 256*m) : proposed n = n%P := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨v, hv⟩ := exception_after hn ne
  have cut : ((n%P < 3*m ∧ v < m) ∨ 256*m ≤ n%P) := (pad_data.1 _ hv.mem).2
  omega

theorem ordinary_middle {n : Nat} (lo : 10 ≤ n/P) (hi : n/P < 500) :
    proposed n = n%P := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨v, hv⟩ := exception_after lo ne
  exact Nat.not_lt_of_ge hv.start hi

theorem high_xor {v h : Nat} (hv : v < N) (hh : h < N) :
    (P+v) ^^^ (v ^^^ h) = P+h := by
  have align : ∀ u, u < N → P ^^^ u = P+u := by
    intro u hu
    have e : P ^^^ (P+u) = u := aligned_xor (by decide) hu
    rw [← e, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, e]
  rw [← align v hv, ← align h hh, Nat.xor_assoc, ← Nat.xor_assoc v,
    Nat.xor_self, Nat.zero_xor]

private theorem pad_via {n k t v h : Nat} (hk : K k) (ht : 0 < t)
    (hu : k+t < n) (hv : v < N) (hh : h < N)
    (first : proposed t = P+v) (other : proposed (n-k-t) = v ^^^ h) :
    Available game proposed n (P+h) := by
  apply from_split hk ht (show 0 < n-k-t by omega) (by omega)
  rw [first, other]
  exact high_xor hv hh

private theorem early_donor {j : Nat} (lo : 2 ≤ j) (hi : j ≤ N-2) :
    proposed (2*P+R j) = P+j := by
  have bd := slot_bounds (show slot (R j) j from ⟨by omega, by octal_omega, rfl⟩)
  apply at_A (j := j) _ _ (by omega) hi <;> unfold P at * <;> omega

private theorem even_pad {n h j : Nat} (start : 500 ≤ n/P) (small : n%P < N)
    (hh : h < 2^14) (lo : 32*m ≤ j) (hi : j < 33*m)
    (hk : K ((Shift.mk j ((n%P : Nat) - ((j ^^^ h : Nat) : Int))).size 100)) :
    Available game proposed n (P+h) := by
  let w := j ^^^ h
  have bd : 3*m ≤ w ∧ w < 256*m := by
    have eq : w / 2^14 = j / 2^14 := by
      unfold w
      rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt hh, Nat.xor_zero]
    octal_omega
  have jp : 2 ≤ j := by octal_omega
  have jn : j ≤ N-2 := by octal_omega
  let k := (Shift.mk j (((n%P : Nat) : Int) - w)).size 100
  let t := 2*P + R j
  have sum : k+t = 102*P+n%P-w := by
    have br := slot_bounds (show slot (R j) j from ⟨by omega,by octal_omega,rfl⟩)
    unfold k t Shift.size
    simp only [if_neg (by omega : j ≠ 0)]
    simp only [N,m,P] at *
    omega
  have rest : 10 ≤ (n-k-t)/P ∧ (n-k-t)%P = w := by octal_omega
  apply pad_via (k := k) (t := t) (v := j) hk (by unfold t; octal_omega) (by octal_omega)
    (by octal_omega) (by octal_omega) (early_donor jp jn)
  exact (ordinary_gap rest.1 (by omega) (by omega)).trans rest.2

private theorem control_pad {n h : Nat} (lo : 500 ≤ n/P) (hi : n/P ≤ 509)
    (hh : h < 2^14)
    (hk : K ((Shift.mk 0 (((n%P : Nat) : Int) - h)).size 100)) :
    Available game proposed n (P+h) := by
  let k := (Shift.mk 0 (((n%P : Nat) : Int) - h)).size 100
  have ek : k = 100*P+n%P-h := by
    unfold k Shift.size
    simp only [if_true]
    octal_omega
  have rest : 10 ≤ (n-k-P)/P ∧ (n-k-P)/P < 500 ∧ (n-k-P)%P = h := by octal_omega
  apply pad_via (k := k) (t := P) (v := 0) hk (by decide) (by octal_omega)
    (by decide) (by octal_omega) (at_multiple (by decide) (by decide) (by decide))
  rw [ordinary_middle rest.1 rest.2.1, rest.2.2, Nat.zero_xor]

private theorem other_pad {n h : Nat} {x : Mark} (start : 8950 ≤ n/P)
    (hh : h < m) (hx : x ∈ controls)
    (hk : K ((Shift.mk 0 (((n%P : Nat) : Int) - x.1 - (x.2 ^^^ h : Nat))).size 100)) :
    Available game proposed n (P+h) := by
  obtain ⟨small, lo, hi⟩ := pad_data.2.1 x hx
  let w := x.2 ^^^ h
  let t := 500*P+x.1
  let k := (Shift.mk 0 (((n%P : Nat) : Int) - x.1 - w)).size 100
  have bd : 3*m ≤ w ∧ w < 256*m := by
    have eq : w / 2^11 = x.2 / 2^11 := by
      unfold w
      rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt (show h < 2^11 from hh), Nat.xor_zero]
    octal_omega
  have ctrl : proposed t = P+x.2 := by
    apply at_high
    rw [show t/P = 500 by unfold t; octal_omega,
        show t%P = x.1 by unfold t; octal_omega]
    exact .inl ⟨hx, by decide, by decide⟩
  have sum : k+t = 600*P+n%P-w := by
    unfold k t Shift.size
    simp only [if_true]
    octal_omega
  have rest : 10 ≤ (n-k-t)/P ∧ (n-k-t)%P = w := by octal_omega
  apply pad_via (k := k) (t := t) (v := x.2) hk (by unfold t; octal_omega)
      (by octal_omega) (by octal_omega) (by octal_omega) ctrl
  exact (ordinary_gap rest.1 (by omega) (by omega)).trans rest.2

/-- The move in the proof of Lemma 6. In all three cases the second heap is
ordinary. -/
theorem supply_request {n v h : Nat} (high : High (n/P) (n%P) v)
    (req : Request (n%P) h) {d : Shift} (hd : padding (n%P) h = some d) :
    Available game proposed n (P+h) := by
  have hk : K (d.size 100) := .inr (.inr ⟨_, _, d, req, hd, rfl⟩)
  have pick : d ∈ candidates (n%P) h := List.mem_of_find?_eq_some hd
  obtain ⟨small, hh, smaller⟩ := req.bounds
  unfold candidates at pick
  split at pick
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp pick
    have := pad_data.2.2 w hw
    exact even_pad (j := 32*m+w) high.start small hh (by omega) (by omega) hk
  · split at pick
    · next big =>
      have upper : n/P ≤ 509 := by
        rcases high.schedule with h | h <;> omega
      rw [List.mem_singleton] at pick
      subst d
      exact control_pad high.start upper hh hk
    · next low =>
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp pick
      have start : 8950 ≤ n/P := by
        rcases high.schedule with h | ⟨_, z, hz, lo, _⟩
        · omega
        · unfold C at lo
          omega
      exact other_pad start (smaller (by omega)) hx hk

theorem intervening (complete : PaddingComplete) {n v h : Nat}
    (high : High (n/P) (n%P) v) (req : Request (n%P) h) :
    Available game proposed n (P+h) := by
  obtain ⟨_, hd⟩ := complete _ _ req
  exact supply_request high req hd

end OctalGame.Direct
