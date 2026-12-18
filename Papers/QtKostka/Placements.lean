module

public import Papers.QtKostka.SingleBlocks

/-!
# Placements with equal entries indistinguishable

A placement is an assignment of actual entries to the reading positions.
For each letter there is a bijection to its block of labels giving that
assignment. The set of assignments forgets the witnessing bijections.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ} {w : ContentWords n α} {T : StandardWord n}
  {e f : Fin n → ℕ}

/-- All refinements without a prescribed descent set. -/
noncomputable def allRefinements (w : ContentWords n α) : Finset (StandardWord n) :=
  Finset.univ.filter fun T => IsRefinement α w.val T

/-- Membership as the family of block bijections. -/
theorem mem_allRefinements :
    T ∈ allRefinements w ↔ IsRefinement α w.val T := by
  simp only [allRefinements, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Assign the entries in any order to the corresponding occurrences. -/
noncomputable def placements (w : ContentWords n α) (e : Fin n → ℕ) :
    Finset (Fin n → ℕ) :=
  (allRefinements w).image fun T : StandardWord n => e ∘ T

/-- A placement is counted by the assigned entries alone. -/
theorem mem_placements :
    f ∈ placements w e ↔ ∃ T : StandardWord n, IsRefinement α w.val T ∧ e ∘ T = f := by
  simp only [placements, Finset.mem_image, mem_allRefinements]

/-- For a standard filling there is just one placement, even if entries repeat. -/
theorem placements_standard (T : StandardWord n) (e : Fin n → ℕ) :
    placements (standardOnesEquiv n T) e = {e ∘ T} := by
  ext f
  rw [mem_placements, Finset.mem_singleton]
  constructor
  · rintro ⟨S, hs, rfl⟩
    exact congrArg (Function.comp e) ((refines_ones_iff _ _).mp hs)
  · rintro rfl
    exact ⟨T, (refines_ones_iff _ _).mpr rfl, rfl⟩

/-- A block permutation on the labels gives another refinement. -/
theorem IsRefinement.blockPerm {v : Fin n → Fin k} (h : IsRefinement α v T)
    {σ : StandardWord n} (hs : BlockPerm α σ) : IsRefinement α v (T.trans σ) :=
  refinement_iff_mem.mpr fun i => (hs _ _).mp (refinement_iff_mem.mp h i)

/-- Relative to any fixed refinement, placements are the distinct block rearrangements. -/
theorem placements_eq_image (h : IsRefinement α w.val T) (u : Admissible n α) :
    placements w (artinPowers u.val) =
      (rearrangements u).image fun v => artinPowers v ∘ T := by
  ext p
  rw [mem_placements, Finset.mem_image]
  constructor
  · rintro ⟨S, hs, rfl⟩
    obtain ⟨v, hv, he⟩ := rearrangements_complete w.property.total u
      (f := artinPowers u.val ∘ (T.symm.trans S)) ⟨_, refinement_blockPerm h hs, fun _ => rfl⟩
    refine ⟨v, hv, ?_⟩
    rw [he]
    funext i
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨σ, hs, he⟩ := mem_rearrangements.mp hv
    exact ⟨_, h.blockPerm hs, funext fun i => (he (T i)).symm⟩

/-- Distinct rearranged exponents yield distinct placements. -/
theorem placement_digits_injective (T : StandardWord n) :
    Function.Injective (fun v : ArtinExponent n => artinPowers v ∘ T) := by
  intro u v h
  exact artinPowers_injective n (T.surjective.injective_comp_right h)

/-- The retention test after Step 3. -/
def BlockDistinct (α : Fin k → ℕ) (e : Fin n → ℕ) : Prop :=
  ∀ a, Set.InjOn e (↑(labelBlock n α a) : Set (Fin n))

/-- When the pair is retained there is exactly one refinement per placement. -/
theorem placement_refinement_injOn (h : BlockDistinct α e) (w : ContentWords n α) :
    Set.InjOn (fun T : StandardWord n => e ∘ T) (↑(allRefinements w) : Set (StandardWord n)) := by
  intro T ht S hs he
  apply Equiv.ext
  intro i
  exact h (w.val i) (refinement_iff_mem.mp (mem_allRefinements.mp ht) i)
    (refinement_iff_mem.mp (mem_allRefinements.mp hs) i) (congrFun he i)

/-- Failure of the test explicitly supplies two equal entries in one block. -/
theorem not_blockDistinct_iff :
    ¬ BlockDistinct α e ↔ ∃ a, ∃ i ∈ labelBlock n α a, ∃ j ∈ labelBlock n α a,
      e i = e j ∧ i ≠ j := by
  simp only [BlockDistinct, Set.InjOn, Finset.mem_coe, not_forall, exists_prop]

end LeanSF.QtKostka
