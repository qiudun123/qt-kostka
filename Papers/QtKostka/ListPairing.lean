module

public import Papers.QtKostka.TableauFormula

/-!
# Independence of the list pairing

All choices of a bijection in every cocharge give the same multiset
of ordered pairs on the full set of tableaux. The change of matching
is a permutation of that set preserving cocharge.
-/

@[expose] public section

namespace LeanSF.QtKostka

open CoefficientField
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}

variable (e : ∀ d, TableauLevel lam d ≃ Fin (orderedDescents μ d lam).length)

/-- The global assignment associated with an arbitrary family of list matchings. -/
noncomputable def alternateAssignment (x : SYT lam) : Finset (Fin n) :=
  assignBy μ (cocharge x) lam (e (cocharge x)) ⟨x,rfl⟩

/-- Rearrange a tableau within its cocharge level so that its old index
is the index prescribed by the alternative bijection. -/
noncomputable def changeMatching (x : SYT lam) : SYT lam :=
  ((tableauIndex μ (cocharge x) lam).symm (e (cocharge x) ⟨x,rfl⟩)).val

/-- The changed tableau has the same cocharge and the newly assigned set. -/
theorem changeMatching_spec (x : SYT lam) :
    cocharge (changeMatching e x) = cocharge x ∧
      tableauD μ (changeMatching e x) = alternateAssignment e x := by
  unfold changeMatching
  refine ⟨((tableauIndex μ (cocharge x) lam).symm (e (cocharge x) ⟨x,rfl⟩)).property, ?_⟩
  rw [tableauD_level, alternateAssignment, assignBy, assignBy, Equiv.apply_symm_apply]

/-- Reindexing in each level is surjective on the whole set of standard tableaux. -/
theorem changeMatching_surjective : Function.Surjective (changeMatching e) := by
  have h (d) (y : TableauLevel lam d) : changeMatching e y.val =
      ((tableauIndex μ d lam).symm (e d y)).val := by
    obtain ⟨y,rfl⟩ := y
    rfl
  intro x
  let y := (e (cocharge x)).symm (tableauIndex μ (cocharge x) lam ⟨x,rfl⟩)
  refine ⟨y.val, ?_⟩
  rw [h _ y]
  simp only [y, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- The induced permutation of the full set. -/
noncomputable def matchingPerm : Equiv.Perm (SYT lam) :=
  Equiv.ofBijective (changeMatching e)
    (Finite.surjective_iff_bijective.mp (changeMatching_surjective e))

/-- The multiset of pairs, without first fixing the cocharge, is independent of e. -/
theorem assignment_pairs :
    Finset.univ.val.map (fun x : SYT lam => (cocharge x,alternateAssignment e x)) =
      Finset.univ.val.map (fun x : SYT lam => (cocharge x,tableauD μ x)) := by
  let f := fun x : SYT lam => (cocharge x,tableauD μ x)
  have he : (fun x : SYT lam => (cocharge x,alternateAssignment e x)) = f ∘ matchingPerm e := by
    funext x
    exact Prod.ext (changeMatching_spec e x).1.symm (changeMatching_spec e x).2.symm
  rw [he, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- Any function of the pair, including the monomial in the tableau formula,
has unchanged sum. -/
theorem assignment_sum {R : Type*} [AddCommMonoid R] (f : ℕ → Finset (Fin n) → R) :
    ∑ x : SYT lam, f (cocharge x) (alternateAssignment e x) =
      ∑ x : SYT lam, f (cocharge x) (tableauD μ x) := by
  rw [← Equiv.sum_comp (matchingPerm e) (fun x => f (cocharge x) (tableauD μ x))]
  apply Finset.sum_congr rfl
  intro x _
  exact (congrArg₂ f (changeMatching_spec e x).1 (changeMatching_spec e x).2).symm

/-- Both the exponent inequality and the whole sum survive a reordering. -/
theorem alternate_tableau_formula :
    (∀ x : SYT lam, degreeShift μ (alternateAssignment e x) ≤ cocharge x) ∧
    modifiedKostka lam μ = ∑ x : SYT lam,
      q ^ (cocharge x - degreeShift μ (alternateAssignment e x)) *
        t ^ majorShift μ (alternateAssignment e x) := by
  constructor
  · intro x
    have h := tableau_shift_le μ (changeMatching e x)
    rwa [(changeMatching_spec e x).1, (changeMatching_spec e x).2] at h
  exact (tableauFormula n lam μ).2.trans
    (assignment_sum e (fun d D => q ^ (d - degreeShift μ D) * t ^ majorShift μ D)).symm

end LeanSF.QtKostka
