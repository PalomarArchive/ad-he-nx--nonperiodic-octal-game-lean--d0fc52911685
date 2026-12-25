module

public import OctalGame.Reduction

@[expose] public section

/-!
PaddingComplete as a finite computation with the value true or false.
-/

namespace OctalGame.Direct

def tops : List Mark :=
  live.filter fun x => live.all fun y => x.1 != y.1 || y.2 ≤ x.2

theorem top_cover :
    (∀ x ∈ live, ∃ y ∈ tops, x.1 = y.1 ∧ x.2 ≤ y.2) ∧ (∀ y ∈ tops, y ∈ live) := by
  decide +kernel

def requests : List Mark := tops.flatMap fun x =>
  ((List.range x.2).filter fun h => decide ((x.1,h) ∉ live)).map fun h => (x.1,h)

theorem mem_requests {r h : Nat} : (r,h) ∈ requests ↔ Request r h := by
  unfold requests
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨a,b⟩, top, mem⟩
    obtain ⟨u, hu, eq⟩ := List.mem_map.mp mem
    change (a,u) = (r,h) at eq
    cases eq
    obtain ⟨low, out⟩ := List.mem_filter.mp hu
    exact ⟨⟨b, top_cover.2 _ top, List.mem_range.mp low⟩, of_decide_eq_true out⟩
  · rintro ⟨⟨v, mem, lt⟩, out⟩
    obtain ⟨⟨a,b⟩, top, eq, le⟩ := top_cover.1 _ mem
    change r = a at eq
    change v ≤ b at le
    subst a
    refine ⟨(r,b), top, List.mem_map.mpr ⟨h, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩⟩
    · exact List.mem_range.mpr (Nat.lt_of_lt_of_le lt le)
    · exact decide_eq_true out

def paddingCheck : Bool := requests.all fun x => (padding x.1 x.2).isSome

theorem paddingCheck_iff : paddingCheck = true ↔ PaddingComplete := by
  unfold paddingCheck
  rw [List.all_eq_true]
  constructor
  · intro test r h req
    have result : (padding r h).isSome = true := test (r,h) (mem_requests.mpr req)
    exact Option.isSome_iff_exists.mp result
  · rintro complete ⟨r,h⟩ mem
    exact Option.isSome_iff_exists.mpr (complete r h (mem_requests.mp mem))

theorem refute_of_check (checked : paddingCheck = true)
    (hits : SplitHits) (avoid : SplitAvoids) : ¬ AllFiniteOctalPeriodic :=
  refute_of_splits (paddingCheck_iff.mp checked) hits avoid

end OctalGame.Direct
