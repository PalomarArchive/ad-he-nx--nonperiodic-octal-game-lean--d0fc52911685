module

public import OctalGame.Realization

@[expose] public section

/-! The blocks in which the labels tᵢ and the sixteen types of copies occur. -/
namespace OctalGame.Direct

theorem register_rows : ∀ d ∈ registers, ∃ q ∈ rows, d=q.reg := by decide +kernel

theorem special_present {b : Nat} {d : Register} (mem : d ∈ registers) :
    Present b (d.b,d.t) ↔ ∃ z, 0 < z ∧ X d.i z ∧ b = C z := by
  obtain ⟨q,hq,rfl⟩ := register_rows _ mem
  obtain ⟨_,_,hs,_,dst,_,side,_,_,pos,_,lt,_⟩ := row_data q hq
  constructor
  · rintro (⟨z,_⟩ | h)
    · have : q.reg.b = 0 := congrArg Prod.fst z
      omega
    · obtain ⟨z,hz,_,_,_,val⟩ := right_info hq h
      change q.reg.t = _ at val
      split at val
      · next good => exact ⟨z,hz,good.2,good.1⟩
      · omega
  · rintro ⟨z,hz,hx,eb⟩
    rw [eb]
    right
    change High (C z) q.reg.b q.reg.t
    rw [show q.reg.b = q.rhs.residue by simp [Side.residue,side,dst], high_at_side hs]
    refine ⟨z,hz,?_,by simp [Side.label, side, dst, hx]⟩
    have right := ((row_iff hq z).mp hx).2
    unfold Side.active
    rw [if_pos side]
    rcases right with a | a
    · exact .inl ⟨a,by omega,by omega⟩
    · exact .inr ⟨a,by omega,by omega⟩

theorem copy_data : ∀ s ∈ sides,
    s.p ∈ registers ∧ s.q ∈ registers ∧ 0 < s.x ∧ 0 < s.y ∧
    (∀ x ∈ controls, s.x ≠ x.1 ∧ s.y ≠ x.1) ∧
    (∀ t ∈ sides, s.x ≠ t.residue ∧ s.y ≠ t.residue ∧
      (s.x=t.x → t=s) ∧ s.x ≠ t.y ∧ s.y ≠ t.x ∧ (s.y=t.y → t=s)) := by
  decide +kernel

def CopyTime (i b : Nat) : Prop :=
  ∃ z, 0 < z ∧ X i z ∧ (b=C z+100 ∨ b=C z+101)

theorem copy_x {b : Nat} {s : Side} (hs : s ∈ sides) :
    Present b (s.x,s.u) ↔ CopyTime s.p.i b := by
  obtain ⟨_,_,pos,_,ctrl,uniq⟩ := copy_data s hs
  constructor
  · rintro (⟨zero,_⟩ | h)
    · have : s.x = 0 := congrArg Prod.fst zero
      omega
    · change High b s.x s.u at h
      rcases h with ⟨hc,_⟩ | ⟨t,ht,eq,_⟩ | ⟨t,ht,z,hz,timing,src⟩
      · exact False.elim ((ctrl _ hc).1 rfl)
      · exact False.elim ((uniq t ht).1 eq)
      · rcases src with ⟨eq,_,hx⟩ | src
        · have e := (uniq t ht).2.2.1 eq
          subst t
          exact ⟨z,hz,hx,timing⟩
        · exact False.elim ((uniq t ht).2.2.2.1 src.1)
  · rintro ⟨z,hz,hx,timing⟩
    exact .inr (.inr (.inr ⟨s,hs,z,hz,timing,.inl ⟨rfl,rfl,hx⟩⟩))

theorem copy_y {b : Nat} {s : Side} (hs : s ∈ sides) :
    Present b (s.y,s.v) ↔ CopyTime s.q.i b := by
  obtain ⟨_,_,_,pos,ctrl,uniq⟩ := copy_data s hs
  constructor
  · rintro (⟨zero,_⟩ | h)
    · have : s.y = 0 := congrArg Prod.fst zero
      omega
    · change High b s.y s.v at h
      rcases h with ⟨hc,_⟩ | ⟨t,ht,eq,_⟩ | ⟨t,ht,z,hz,timing,src⟩
      · exact False.elim ((ctrl _ hc).2 rfl)
      · exact False.elim ((uniq t ht).2.1 eq)
      · rcases src with src | ⟨eq,_,hx⟩
        · exact False.elim ((uniq t ht).2.2.2.2.1 src.1)
        · have e := (uniq t ht).2.2.2.2.2 eq
          subst t
          exact ⟨z,hz,hx,timing⟩
  · rintro ⟨z,hz,hx,timing⟩
    exact .inr (.inr (.inr ⟨s,hs,z,hz,timing,.inr ⟨rfl,rfl,hx⟩⟩))

end OctalGame.Direct
