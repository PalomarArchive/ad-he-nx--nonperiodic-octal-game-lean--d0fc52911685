module

public import OctalGame.Timing

@[expose] public section

/-! The counterexample follows from the finite computation `paddingCheck`, which
is done in Verified.lean. -/

namespace OctalGame.Direct

theorem main_iff_high (b r : Nat) : MainHit b r ↔ ∃ v, High b r v := by
  rw [main_alternatives]
  constructor
  · rintro (⟨x,hx,fire⟩ | ⟨s,hs,fire⟩)
    · obtain ⟨eq,l,u⟩ := seed_timing.mp fire
      subst r
      exact ⟨x.2,.inl ⟨hx,l,u⟩⟩
    · obtain ⟨hp,hq,_⟩ := copy_data s hs
      rw [seed_side_timing hs, combine_timing hs, relay_timing hp, relay_timing hq] at fire
      rcases fire with ⟨hr,seed⟩ | ⟨hr,sum⟩ | ⟨hr,z,hz,hx,tm⟩ | ⟨hr,z,hz,hx,tm⟩
      · obtain ⟨z,hz,active⟩ := (active_iff hs b).mpr (.inl seed)
        exact ⟨s.label b z,.inr (.inl ⟨s,hs,hr,z,hz,active,rfl⟩)⟩
      · obtain ⟨z,hz,active⟩ := (active_iff hs b).mpr (.inr sum)
        exact ⟨s.label b z,.inr (.inl ⟨s,hs,hr,z,hz,active,rfl⟩)⟩
      · exact ⟨s.u,.inr (.inr ⟨s,hs,z,hz,tm,.inl ⟨hr,rfl,hx⟩⟩)⟩
      · exact ⟨s.v,.inr (.inr ⟨s,hs,z,hz,tm,.inr ⟨hr,rfl,hx⟩⟩)⟩
  · rintro ⟨v,high⟩
    rcases high with ⟨hc,l,u⟩ | ⟨s,hs,hr,z,hz,active,_⟩ | ⟨s,hs,z,hz,tm,src⟩
    · exact .inl ⟨(r,v),hc,seed_timing.mpr ⟨rfl,l,u⟩⟩
    · refine .inr ⟨s,hs,?_⟩
      rcases (active_iff hs b).mp ⟨z,hz,active⟩ with seed | sum
      · exact .inl ((seed_side_timing hs b r).mpr ⟨hr,seed⟩)
      · exact .inr (.inl ((combine_timing hs b r).mpr ⟨hr,sum⟩))
    · obtain ⟨hp,hq,_⟩ := copy_data s hs
      refine .inr ⟨s,hs,.inr (.inr ?_)⟩
      rcases src with ⟨hr,_,hx⟩ | ⟨hr,_,hx⟩
      · exact .inl ((relay_timing hp).mpr ⟨hr,z,hz,hx,tm⟩)
      · exact .inr ((relay_timing hq).mpr ⟨hr,z,hz,hx,tm⟩)

theorem split_hits : SplitHits :=
  fun n _ => (split_iff_main n).trans (main_iff_high _ _)

/-- If the computation succeeds, then g* is the nim-sequence of the game. -/
theorem identification_of_check (verified : paddingCheck = true) :
    nim game = proposed :=
  identify_of_tail (tail_of_splits (paddingCheck_iff.mp verified) split_hits split_avoids)

theorem negative_of_check (verified : paddingCheck = true) : ¬ AllFiniteOctalPeriodic :=
  refute_of_check verified split_hits split_avoids

end OctalGame.Direct
