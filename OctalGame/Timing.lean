module

public import OctalGame.Inputs

@[expose] public section

/-! The sums of the blocks for the four kinds of main removals, see §7. -/
namespace OctalGame.Direct

def seedSide (s : Side) : Main :=
  seed (C s.dst.i - (if s.second then 12 else 53)) s.residue

theorem ordered_moves : mainMoves =
    controls.map (fun x => seed 497 x.1) ++
    (sides.filter (fun s => s.dst.i != 6)).map seedSide ++
    sides.flatMap (fun s => [combine s, relay s.x s.p, relay s.y s.q]) := by
  decide +kernel

theorem main_alternatives (b r : Nat) :
    MainHit b r ↔
      (∃ x ∈ controls, Fires b r (seed 497 x.1)) ∨
      (∃ s ∈ sides, (s.dst.i ≠ 6 ∧ Fires b r (seedSide s)) ∨
        Fires b r (combine s) ∨ Fires b r (relay s.x s.p) ∨ Fires b r (relay s.y s.q)) := by
  unfold MainHit
  rw [ordered_moves]
  constructor
  · rintro ⟨a,ha,fire⟩
    simp only [List.mem_append,List.mem_map,List.mem_flatMap,List.mem_filter,bne_iff_ne,
      List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with (⟨x,hx,rfl⟩ | ⟨s,⟨hs,ok⟩,rfl⟩) | ⟨s,hs,rfl | rfl | rfl⟩
    · exact .inl ⟨x,hx,fire⟩
    · exact .inr ⟨s,hs,.inl ⟨ok,fire⟩⟩
    · exact .inr ⟨s,hs,.inr (.inl fire)⟩
    · exact .inr ⟨s,hs,.inr (.inr (.inl fire))⟩
    · exact .inr ⟨s,hs,.inr (.inr (.inr fire))⟩
  · rintro (⟨x,hx,fire⟩ | ⟨s,hs,⟨ok,fire⟩ | fire | fire | fire⟩)
    all_goals
      refine ⟨_,?_,fire⟩
      simp only [List.mem_append,List.mem_map,List.mem_flatMap,List.mem_filter,bne_iff_ne,
        List.mem_cons,List.not_mem_nil,or_false]
    · exact .inl (.inl ⟨x,hx,rfl⟩)
    · exact .inl (.inr ⟨s,⟨hs,ok⟩,rfl⟩)
    · exact .inr ⟨s,hs,.inl rfl⟩
    · exact .inr ⟨s,hs,.inr (.inl rfl)⟩
    · exact .inr ⟨s,hs,.inr (.inr rfl)⟩

theorem seed_timing {b r e t : Nat} :
    Fires b r (seed e t) ↔ r=t ∧ e+3 ≤ b ∧ b ≤ e+12 := by
  change (r=t ^^^ 0 ∧ ∃ c f, Present c (0,0) ∧ (f=2 ∨ f=3) ∧ b=e+c+f) ↔ _
  rw [Nat.xor_zero]
  constructor
  · rintro ⟨eq,c,f,pc,pf,eb⟩
    have := present_zero.mp pc
    omega
  · rintro ⟨eq,l,u⟩
    by_cases h : b=e+12
    · exact ⟨eq,9,3,present_zero.mpr (by decide),.inr rfl,by omega⟩
    · exact ⟨eq,b-e-2,2,present_zero.mpr (by omega),.inl rfl,by omega⟩

theorem relay_timing {b r t : Nat} {d : Register} (mem : d ∈ registers) :
    Fires b r (relay t d) ↔ r=t ∧ CopyTime d.i b := by
  change (r=(t ^^^ d.t) ^^^ d.t ∧
    ∃ c f, Present c (d.b,d.t) ∧ (f=2 ∨ f=3) ∧ b=98+c+f) ↔ _
  rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  constructor
  · rintro ⟨eq,c,f,pc,pf,eb⟩
    obtain ⟨z,hz,hx,ec⟩ := (special_present mem).mp pc
    exact ⟨eq,z,hz,hx,by omega⟩
  · rintro ⟨eq,z,hz,hx,eb⟩
    have pc := (special_present (b := C z) mem).mpr ⟨z,hz,hx,rfl⟩
    rcases eb with e | e
    · exact ⟨eq,_,2,pc,.inl rfl,by omega⟩
    · exact ⟨eq,_,3,pc,.inr rfl,by omega⟩

def SumTime (s : Side) (b : Nat) : Prop :=
  ∃ z, 0 < z ∧ s.sum z ∧
    (if s.second then C z-2 ≤ b ∧ b ≤ C z else C z-50 ≤ b ∧ b ≤ C z-48)

def SeedTime (s : Side) (b : Nat) : Prop :=
  s.dst.i ≠ 6 ∧
    (if s.second then C s.dst.i-9 ≤ b ∧ b ≤ C s.dst.i
     else C s.dst.i-50 ≤ b ∧ b ≤ C s.dst.i-41)

theorem side_pos {s : Side} (hs : s ∈ sides) : 0 < s.dst.i := by
  have check : ∀ t ∈ sides, 0 < t.dst.i := by decide +kernel
  exact check s hs

theorem seed_side_timing {s : Side} (hs : s ∈ sides) (b r : Nat) :
    (s.dst.i ≠ 6 ∧ Fires b r (seedSide s)) ↔ r=s.residue ∧ SeedTime s b := by
  have := side_pos hs
  unfold seedSide SeedTime
  rw [seed_timing]
  have lower : 53 ≤ C s.dst.i := by unfold C; omega
  cases flag : s.second <;> simp [flag] <;> omega

private theorem center_sum {x y : Nat} (hx : 0 < x) (hy : 0 < y) :
    C (x+y) = C x + C y + 1000 := by
  unfold C
  omega

private theorem sum_timing {b : Nat} {s : Side} :
    (∃ c f, CopyTime s.p.i c ∧ CopyTime s.q.i f ∧
      b=(if s.second then 798 else 750)+c+f) ↔ SumTime s b := by
  constructor
  · rintro ⟨c,f,⟨x,hx,xm,xc⟩,⟨y,hy,ym,yf⟩,eb⟩
    refine ⟨x+y,by omega,⟨x,y,hx,hy,rfl,xm,ym⟩,?_⟩
    rw [center_sum hx hy]
    cases flag : s.second <;> simp [flag] at eb ⊢ <;> omega
  · rintro ⟨z,hz,⟨x,y,hx,hy,eq,xm,ym⟩,eb⟩
    let shift := if s.second then 798 else 750
    have interval : shift + C x + C y + 200 ≤ b ∧ b ≤ shift + C x + C y + 202 := by
      unfold shift
      rw [← eq, center_sum hx hy] at eb
      cases flag : s.second <;> simp [flag] at eb ⊢ <;> omega
    by_cases first : b = shift + C x + C y + 200
    · exact ⟨C x+100,C y+100,⟨x,hx,xm,.inl rfl⟩,⟨y,hy,ym,.inl rfl⟩,by unfold shift at *; omega⟩
    by_cases mid : b = shift + C x + C y + 201
    · exact ⟨C x+101,C y+100,⟨x,hx,xm,.inr rfl⟩,⟨y,hy,ym,.inl rfl⟩,by unfold shift at *; omega⟩
    · exact ⟨C x+101,C y+101,⟨x,hx,xm,.inr rfl⟩,⟨y,hy,ym,.inr rfl⟩,by unfold shift at *; omega⟩

theorem combine_timing {s : Side} (hs : s ∈ sides) (b r : Nat) :
    Fires b r (combine s) ↔ r=s.residue ∧ SumTime s b := by
  change (r=s.u ^^^ s.v ∧ ∃ c f, Present c (s.x,s.u) ∧ Present f (s.y,s.v) ∧
        b=(if s.second then 798 else 750)+c+f) ↔ _
  have xor := table_shapes.2.2.2.2.1 s hs
  simp only [xor, copy_x hs, copy_y hs, sum_timing]

theorem active_iff {s : Side} (hs : s ∈ sides) (b : Nat) :
    (∃ z, 0 < z ∧ s.active b z) ↔ SeedTime s b ∨ SumTime s b := by
  constructor
  · rintro ⟨z,hz,act⟩
    unfold Side.active at act
    cases flag : s.second <;> simp only [flag,Bool.false_eq_true,if_true,if_false] at act <;>
      rcases act with ⟨sum,range⟩ | ⟨⟨ne,eq⟩,range⟩
    all_goals first
      | exact .inr ⟨z,hz,sum,by simpa only [flag,Bool.false_eq_true,if_true,if_false] using range⟩
      | exact .inl ⟨ne,by simpa only [flag,Bool.false_eq_true,if_true,if_false,eq] using range⟩
  · rintro (⟨ne,range⟩ | ⟨z,hz,sum,range⟩)
    · refine ⟨s.dst.i,side_pos hs,?_⟩
      unfold Side.active
      cases flag : s.second <;> simp only [flag,Bool.false_eq_true,if_true,if_false] at range ⊢ <;>
        exact .inr ⟨⟨ne,True.intro⟩,range⟩
    · refine ⟨z,hz,?_⟩
      unfold Side.active
      cases flag : s.second <;> simp only [flag,Bool.false_eq_true,if_true,if_false] at range ⊢ <;>
        exact .inl ⟨sum,range⟩

end OctalGame.Direct
