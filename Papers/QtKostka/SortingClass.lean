module

public import Papers.QtKostka.SignLayerDual

/-!
# Sorting on invariant classes and the transpose map

The algebra product can be computed on a fixed representative before
projection. The three explicit pairing formulas then determine the dual
map on every class in the opposite invariant quotient.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace Module

variable {n k l : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)}
  {α : Fin k → ℕ} {β : Fin l → ℕ} {d s : ℤ}

/-- An intertwining map commutes with the entire sorting product. -/
theorem sortingOperator_commute {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {U : Fin (n-1) → Module.End R V}
    {H : Fin (n-1) → Module.End R W} (t : R) (p : V →ₗ[R] W)
    (h : ∀ i v, p (U i v) = H i (p v)) (r : List (Fin (n-1))) (v : V) :
    p (sortingOperator t U r v) = sortingOperator t H r (p v) := by
  induction r generalizing v with
  | nil => rfl
  | cons i r ih =>
    rw [sortingOperator_cons, sortingOperator_cons, ih, map_sub, map_smul, h]

/-- The sorting operator on F computed on the original subspace. -/
noncomputable def sortFirst (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℤ)
    (r : List (Fin (n-1))) : Module.End (ColorField n) (firstSpace μ d D) :=
  sortingOperator (tau n) (restrictedGenerators (firstSpace_stable μ D d)) r

/-- Forgetting the degree bound gives the ambient sorting operator. -/
theorem sortFirst_val (r : List (Fin (n-1))) (f : firstSpace μ d D) :
    (sortFirst μ D d r f).val = sortingOperator (tau n) (fiberOperator μ D false) r f.val :=
  sortingOperator_commute (U := restrictedGenerators (firstSpace_stable μ D d))
    (H := fiberOperator μ D false) _ (firstSpace μ d D).subtype (fun _ _ => rfl) r f

/-- Forgetting the preceding degree gives the sorting operator on classes. -/
theorem sortFirst_project (r : List (Fin (n-1))) (f : firstSpace μ d D) :
    layerProjection _ (firstSpace μ (d-1) D) (sortFirst μ D d r f) =
      sortingOperator (tau n) (firstGraded μ D d) r (layerProjection _ (firstSpace μ (d-1) D) f) :=
  sortingOperator_commute (U := restrictedGenerators (firstSpace_stable μ D d))
    (H := firstGraded μ D d) _ (layerProjection _ _) (fun _ _ => rfl) r f

/-- The dual map on the spaces in the paper, transported by the two proved pairings. -/
noncomputable def dualSorting (μ : Nat.Partition n) (D : Finset (Fin n))
    (hα : IsWeakComposition n α) (β : Fin l → ℕ) (r : List (Fin (n-1)))
    (hs : s = (n.choose 2 : ℤ) - d) :
    fixedSpace β (tau n) (lastGraded μ D s) →ₗ[ColorField n] LowerLayer μ D α s :=
  (wordLayerPairing μ D hα hs).symm.toLinearMap.comp
    ((sortingMap α β (tau n) (firstGraded μ D d) r).dualMap.comp
      (signLayerDual μ D β hs).toLinearMap)

/-- Opposite sorting followed by summation, in the next lower space. -/
noncomputable def oppositeWord (α : Fin k → ℕ) (r : List (Fin (n-1)))
    (g : invariantLast μ s D β) : lowerSpace μ D α (s+1) :=
  ⟨oppositeSum μ D α r g.val, output_le_lowerSpace μ D α β r s
    (oppositeSum_mem_output α r g.property)⟩

/-- Values of the transposed map on the original invariant representatives. -/
theorem sorting_dual_value (hα : IsWeakComposition n α) (r : List (Fin (n-1)))
    (hs : s = (n.choose 2 : ℤ) - d) (g : invariantLast μ s D β) (f : invariantFirst μ d D α) :
    signLayerDual μ D β hs (lastFixedProjection μ D s β g)
      (sortingMap α β (tau n) (firstGraded μ D d) r (firstFixedProjection μ D d α f)) =
    wordLayerPairing μ D hα hs
      (layerProjection _ (lowerSpace μ D α s) (oppositeWord α r g)) (firstFixedProjection μ D d α f) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let v : firstSpace μ d D := ⟨f.val, (mem_blockInvariants.mp f.property).1⟩
  change signLayerDual μ D β hs (lastFixedProjection μ D s β g)
    ((signRelations β (firstGraded μ D d)).mkQ
      (sortingOperator (tau n) (firstGraded μ D d) r (layerProjection _ (firstSpace μ (d-1) D) v))) = _
  rw [← sortFirst_project, signLayerDual_apply, wordLayerPairing_apply, sortFirst_val,
    fiberSorting_adjoint]
  exact pairing_refinementSum hα f (oppositeProduct (fiberOperator μ D true) r g.val)

/-- The dual map sends a class to the class of the sum of its oppositely sorted values. -/
theorem dualSorting_apply (hα : IsWeakComposition n α) (r : List (Fin (n-1)))
    (hs : s = (n.choose 2 : ℤ) - d) (g : invariantLast μ s D β) :
    dualSorting μ D hα β r hs (lastFixedProjection μ D s β g) =
      layerProjection _ (lowerSpace μ D α s) (oppositeWord α r g) := by
  apply (wordLayerPairing μ D hα hs).injective
  rw [dualSorting, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro v
  obtain ⟨f, rfl⟩ := firstFixedProjection_surjective μ D d α v
  exact sorting_dual_value hα r hs g f

end LeanSF.QtKostka
