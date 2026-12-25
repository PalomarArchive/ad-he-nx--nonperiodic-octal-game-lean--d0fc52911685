module

public import OctalGame.Tests

@[expose] public section

/-! The moves to a single heap between the two tests, see §7. -/
namespace OctalGame.Direct

theorem left_info {q : Row} (hq : q ∈ rows) {b h : Nat} (high : High b q.reg.a h) :
    ∃ z, 0 < z ∧ q.lhs.succeeds z ∧ C z-50 ≤ b ∧ b ≤ C z-41 ∧ h = q.reg.f := by
  obtain ⟨_, hs, _, dst, _, side, _⟩ := row_data q hq
  rw [show q.reg.a = q.lhs.residue by simp [Side.residue, side, dst]] at high
  obtain ⟨z, hz, act, val⟩ := (high_at_side hs).mp high
  have band := Side.band act hz
  simp only [side, Bool.false_eq_true, if_false] at band
  exact ⟨z, hz, Side.active_success act, band.1, band.2,
    by simpa [Side.label, side, dst] using val⟩

open Classical in
theorem right_info {q : Row} (hq : q ∈ rows) {b h : Nat} (high : High b q.reg.b h) :
    ∃ z, 0 < z ∧ q.rhs.succeeds z ∧ C z-9 ≤ b ∧ b ≤ C z ∧
      h = if b = C z ∧ X q.reg.i z then q.reg.t else q.reg.f := by
  obtain ⟨_, _, hs, _, dst, _, side, _⟩ := row_data q hq
  rw [show q.reg.b = q.rhs.residue by simp [Side.residue, side, dst]] at high
  obtain ⟨z, hz, act, val⟩ := (high_at_side hs).mp high
  have band := Side.band act hz
  simp only [side, if_true] at band
  exact ⟨z, hz, Side.active_success act, band.1, band.2,
    by simpa [Side.label, side, dst] using val⟩

theorem left_place {q : Row} (hq : q ∈ rows) {z : Nat} (hz : 0 < z)
    (suc : q.lhs.succeeds z) : High (C z-50) q.reg.a q.reg.f := by
  obtain ⟨_, hs, _, dst, _, side, _⟩ := row_data q hq
  rw [show q.reg.a = q.lhs.residue by simp [Side.residue, side, dst]]
  exact (high_at_side hs).mpr ⟨z, hz, Side.start_left side suc, by simp [Side.label, side, dst]⟩

private theorem close_blocks {n t : Nat} (ht : t < n) (hv : V (n-t)) :
    t/P ≤ n/P ∧ n/P ≤ t/P + 61 := by
  have := V_lt hv
  octal_omega

private theorem long_precision :
    ∀ k ∈ longSteps, 50*P-m < k ∧ k < 50*P+m := by decide +kernel

/-- A removal in V that connects the two tests leads from block C z to block
C z - 50. The four numbers 50P + bᵢ - aᵢ differ from 50P by less than m. -/
theorem only_fifty {n t z : Nat} (hz : 0 < z) (v : V (n-t))
    (rn : n%P < m) (rt : t%P < m)
    (lo : C z-50 ≤ t/P) (hi : t/P ≤ C z-41)
    (lo' : C z-9 ≤ n/P) (hi' : n/P ≤ C z) :
    n/P = C z ∧ t/P = C z-50 := by
  have cz : 50 ≤ C z := by unfold C; omega
  rcases v.2 with short | middle | long
  · octal_omega
  · octal_omega
  · have := long_precision _ long
    octal_omega

/-- If g*(n) is high, then no move to a single heap has this value. -/
theorem no_self_subtraction {n t v : Nat} (h : High (n/P) (n%P) v)
    (ht : t < n) (hv : V (n-t)) (eq : proposed t = P+v) : False := by
  have near := close_blocks ht hv
  have start := h.start
  have src := high_of_value (by omega) eq
  have ne : n%P ≠ t%P := fun e => hv.1 (by octal_omega)
  obtain ⟨q, hq, val, order⟩ := shared_labels _ h.mem _ src.mem ne rfl
  change v = q.reg.f at val
  change (n%P = q.reg.a ∧ t%P = q.reg.b) ∨ (n%P = q.reg.b ∧ t%P = q.reg.a) at order
  rcases order with ⟨rn, rt⟩ | ⟨rn, rt⟩
  · rw [rn] at h
    rw [rt] at src
    obtain ⟨z, hz, _, lo, hi, _⟩ := left_info hq h
    obtain ⟨w, hw, _, lo', hi', _⟩ := right_info hq src
    unfold C at lo hi lo' hi'
    omega
  · rw [rn] at h
    rw [rt] at src
    obtain ⟨z, hz, lhs, lo, hi, _⟩ := left_info hq src
    obtain ⟨w, hw, rhs, lo', hi', label⟩ := right_info hq h
    have same : z = w := by unfold C at lo hi lo' hi'; omega
    subst w
    obtain ⟨_, _, _, _, _, _, _, _, ua, _, ub, lt, _⟩ := row_data q hq
    have fifty := only_fifty hz hv (by omega) (by omega) lo hi lo' hi'
    have success := (row_iff hq z).mpr ⟨lhs,rhs⟩
    rw [if_pos ⟨fifty.1,success⟩] at label
    omega

/-- If the label at n is tᵢ, then the value P + fᵢ is available by a move to a
single heap. -/
theorem smaller_designated {n h v : Nat} (high : High (n/P) (n%P) v)
    (mem : (n%P,h) ∈ live) (lt : h < v) : Available game proposed n (P+h) := by
  obtain ⟨q, hq, rn, hf, vt⟩ := label_order _ mem _ high.mem rfl lt
  change n%P = q.reg.b at rn
  change h = q.reg.f at hf
  change v = q.reg.t at vt
  rw [rn] at high
  obtain ⟨z, hz, _, _, _, label⟩ := right_info hq high
  obtain ⟨_, _, _, _, _, _, _, la, ua, lb, ub, _, long⟩ := row_data q hq
  split at label
  · next cond =>
    have last := cond.1
    have left := ((row_iff hq z).mp cond.2).1
    let t := (C z-50)*P + q.reg.a
    have cz : 50 < C z := by unfold C; omega
    have tp : t/P = C z-50 := by unfold t; octal_omega
    have tr : t%P = q.reg.a := by unfold t; octal_omega
    have hp : High (t/P) (t%P) h := by rw [tp, tr, hf]; exact left_place hq hz left
    apply step_from (t := t) (by octal_omega) (by octal_omega) _ (at_high hp)
    rw [show n-t = 50*P+q.reg.b-q.reg.a by octal_omega]
    exact ⟨(long_steps.2 _ long).2.2, .inr (.inr long)⟩
  · omega

end OctalGame.Direct
