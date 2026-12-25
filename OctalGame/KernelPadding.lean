module

public import OctalGame.Fallback

@[expose] public section

/-! Every request has a free candidate (Lemma 2). The proof finds some free
candidate; the game uses the first one in the order of the paper. -/

namespace OctalGame.Direct.Certificate

theorem even_case {r h : Nat} (req : Request r h) (parity : r%2=h%2) :
    ∃ a, padding r h = some a := by
  have candidate : ∀ w ∈ masks, tc r h (32*m+w) ∈ candidates r h := by
    intro w hw
    unfold candidates
    rw [if_pos parity]
    exact List.mem_map.mpr ⟨w, hw, rfl⟩
  by_cases spare : (tc r h 67583).free = true
  · exact found (candidate 2047 (by decide)) spare
  have no_rescue : ∀ c, inverse 65536 backupT c = true → (r:Int)-65536-h ≠ c := by
    intro c checked eq
    have result := inverse_sound checked req eq.symm
    rw [backupT,if_pos parity] at result
    exact spare result
  have bit : 65536 ^^^ h = 65536+h :=
    xor_aligned (k := 16) (by have := req.bounds.2.1; omega) (by decide)
  have mem : (Shift.mk 65536 ((r:Int)-65536-h)) ∈ candidates r h := by
    have eq : tc r h 65536 = Shift.mk 65536 ((r:Int)-65536-h) := by
      unfold tc
      rw [bit]
      congr 1
      omega
    rw [← eq]
    exact candidate 0 (by decide)
  apply found mem
  let c := (r:Int)-65536-h
  have rng : (Shift.mk 65536 c).inRange = true := by
    have hr := req.bounds.1
    have hh := req.bounds.2.1
    unfold Shift.inRange c
    apply decide_eq_true
    octal_omega
  have odd : (Shift.mk 65536 c).size 100 % 2 = 1 := by
    have hh := req.bounds.2.1
    unfold Shift.size c
    simp only [if_neg (by decide : (65536 : Nat) ≠ 0)]
    octal_omega
  change (Shift.mk 65536 c).free = true
  unfold Shift.free Shift.allowed
  simp only [rng, odd, if_neg (by decide : (65536 : Nat) ≠ 0), Bool.and_eq_true,
    beq_self_eq_true, true_and, List.all_eq_true, bne_iff_ne]
  exact ⟨fun y hy => no_rescue _ (t_exclusion_rescue y hy),
    fun x hx => no_rescue _ (t_match_rescue x hx)⟩

theorem control_case {r h : Nat} (req : Request r h) (parity : r%2≠h%2)
    (control : 256*m ≤ r) : ∃ a, padding r h = some a := by
  have table : ∀ x ∈ live, 256*m ≤ x.1 → x ∈ controls := by decide +kernel
  obtain ⟨v,hv,lt⟩ := req.1
  have member := table _ hv control
  have bd := req.bounds
  have pos : 0 < (r:Int)-h := by octal_omega
  have odd : ((r:Int)-h)%2=1 := by omega
  have neg : possible ((r:Int)-h) ≠ true := by
    intro test
    unfold possible at test
    rw [if_neg (fun ne => ne odd), if_pos pos] at test
    have fail : (r:Int)-h ≤ (r:Int)-v ∨ (r:Int) < (r:Int)-h :=
      of_decide_eq_true (List.all_eq_true.mp test _ member)
    omega
  apply found (d := ⟨0,(r:Int)-h⟩)
  · unfold candidates
    rw [if_neg parity, if_pos control]
    exact List.mem_singleton.mpr rfl
  · apply safe_free
    unfold safe
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (by octal_omega),
      (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr neg)⟩

theorem odd_case {r h : Nat} (req : Request r h) (parity : r%2≠h%2)
    (low : r < 256*m) : ∃ a, padding r h = some a := by
  have candidate : ∀ x ∈ controls, Shift.mk 0 (sc r h x.1 x.2) ∈ candidates r h := by
    intro x hx
    unfold candidates
    rw [if_neg parity,if_neg (Nat.not_le_of_lt low)]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨v,hv,_⟩ := req.1
  have hr : r < 3*m := by
    rcases (pad_data.1 _ hv).2 with p | p
    · exact p.1
    · exact False.elim (Nat.not_le_of_lt low p)
  have hh := req.bounds.2.2 low
  let c : Int := (r:Int)-532480-h
  have range : -534528 < c ∧ c < -526336 := by unfold c; octal_omega
  have odd : c%2=1 := by unfold c; omega
  by_cases bad : c ∈ first
  · have rescue := inverse_sound (s_rescue c bad) req rfl
    rcases (Bool.or_eq_true _ _).mp rescue with b | b
    · exact found (candidate (557057,10239) (by decide)) (safe_free b)
    · exact found (candidate (589824,8874) (by decide)) (safe_free b)
  · have ok : safe c = true := by
      have neg : possible c ≠ true := by
        unfold possible
        rw [if_neg (fun ne => ne odd),if_neg (by omega),if_pos range]
        exact fun e => bad (List.contains_iff_mem.mp e)
      exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (by octal_omega),
        (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr neg)⟩
    have eq : sc r h 524288 8192 = c := by
      have bit : 8192 ^^^ h = 8192+h :=
        xor_aligned (k := 13) (by octal_omega) (by decide)
      unfold sc c
      rw [bit]
      omega
    apply found (candidate (524288,8192) (by decide))
    apply safe_free
    exact eq.symm ▸ ok

theorem complete : PaddingComplete := by
  intro r h req
  by_cases parity : r%2=h%2
  · exact even_case req parity
  by_cases big : 256*m ≤ r
  · exact control_case req parity big
  · exact odd_case req parity (by omega)

end OctalGame.Direct.Certificate
