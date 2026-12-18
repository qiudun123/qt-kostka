module

public import Papers.QtKostka.SortingSequence
public import Papers.QtKostka.SortingRank

/-!
# The sorting map for an actual partition

The positions are those returned by Step 2. The maps and both output
spaces use the row lengths of the partition and its conjugate.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Module
open scoped Classical

variable {n : ℕ} {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Successive left indices recorded while sorting ρ. -/
noncomputable def sortingSteps (lam : Nat.Partition n) : List (Fin (n-1)) :=
  leftmostSteps (sortingWord lam)

/-- The sorting algorithm sends the input to the column-constant word. -/
theorem sortingSteps_result (lam : Nat.Partition n) :
    executeSwaps (sortingSteps lam) (sortingWord lam) = initialWord lam.conjugate := by
  rw [executeSwaps_eq, sortingSteps, swapPermutation_leftmostSteps, rowPermutation,
    standardize_sortingWord]
  funext i
  obtain ⟨u, rfl⟩ := (columnPositions lam).surjective i
  change sortingWord lam ((rowToColumn lam).symm (columnIndex u)) =
    initialWord lam.conjugate (columnIndex u)
  rw [columnToRow_at, sortingWord_at]
  exact labelBlock_unique (columnIndex_mem u)
    (refinement_iff_mem.mp (initialWord_refinement lam.conjugate) _)

/-- The permutation equations with both orders of multiplication. -/
theorem sortingSteps_products (lam : Nat.Partition n) :
    swapPermutation n (sortingSteps lam) = rowPermutation (sortingWord lam) ∧
    swapPermutation n (sortingSteps lam).reverse = rowPermutation (columnWord lam) := by
  rw [sortingSteps, swapPermutation_reverse, swapPermutation_leftmostSteps, rowPermutation_inverse]
  exact ⟨rfl, rfl⟩

/-- Applying the recorded exchanges to a⁰ gives b. -/
theorem sortingSteps_initial (lam : Nat.Partition n) :
    executeSwaps (sortingSteps lam) (initialWord lam) = columnWord lam := by
  rw [executeSwaps_eq, (sortingSteps_products lam).1, rowPermutation, standardize_sortingWord]
  funext i
  obtain ⟨u, rfl⟩ := (columnPositions lam).surjective i
  change initialWord lam ((rowToColumn lam).symm (columnIndex u)) = columnWord lam (columnIndex u)
  rw [columnToRow_at, columnWord_at, initialWord_at]

/-- Both permutations have length u, which is also the inversion number of b. -/
theorem sortingSteps_length (lam : Nat.Partition n) :
    (sortingSteps lam).length = ordinaryInversions (rowPermutation (sortingWord lam)) ∧
    (sortingSteps lam).length = ordinaryInversions (rowPermutation (columnWord lam)) ∧
    (sortingSteps lam).length = ordinaryInversions (columnWord lam) := by
  have h : (sortingSteps lam).length = ordinaryInversions (rowPermutation (sortingWord lam)) :=
    (leftmostSteps_length _).trans (rowPermutation_inversions _).symm
  have h' := h
  rw [← ordinaryInversions_symm, ← rowPermutation_inverse] at h'
  exact ⟨h, h', h'.trans (rowPermutation_inversions _)⟩

/-- The expression for the permutation of b is reduced. -/
theorem sortingSteps_reverse_reduced (lam : Nat.Partition n) (r : List (Fin (n-1)))
    (hr : swapPermutation n r = rowPermutation (columnWord lam)) :
    (sortingSteps lam).reverse.length ≤ r.length := by
  rw [List.length_reverse, (sortingSteps_length lam).2.1, ← hr]
  exact swapPermutation_bound n r

/-- The element of the Hecke algebra in Definition 5.3. -/
noncomputable def partitionSortingElement (lam : Nat.Partition n) (t : R) :
    TypeAHecke.Hecke n t :=
  sortingElement n t (sortingSteps lam)

/-- Formula (67), specialized to the actual leftmost exchanges. -/
noncomputable def partitionSortingMap (lam : Nat.Partition n) (t : R)
    (U : Fin (n-1) → Module.End R V) :
    fixedSpace (partitionRow lam) t U →ₗ[R] SignQuotient (partitionRow lam.conjugate) U :=
  sortingMap (partitionRow lam) (partitionRow lam.conjugate) t U (sortingSteps lam)

/-- Action of the specified product followed by the quotient map. -/
theorem partitionSortingMap_apply (lam : Nat.Partition n) (t : R)
    (ρ : TypeAHecke.Hecke n t →ₐ[R] Module.End R V) (v : moduleInvariants (partitionRow lam) t ρ) :
    partitionSortingMap lam t (fun i => ρ (TypeAHecke.generator n t i)) v =
      (signRelations (partitionRow lam.conjugate)
        (fun i => ρ (TypeAHecke.generator n t i))).mkQ
          (ρ (partitionSortingElement lam t) v.val) :=
  sortingMap_apply _ _ _ _ _ _

/-- The output space of (74) for the diagram and the prescribed list. -/
noncomputable def partitionOutput (lam μ : Nat.Partition n) (D : Finset (Fin n)) (s : ℤ) :=
  outputSpace μ D (partitionRow lam) (partitionRow lam.conjugate) (sortingSteps lam) s

/-- Both containments in Theorem 5.7. -/
theorem partitionOutput_bounds (lam μ : Nat.Partition n) (D : Finset (Fin n)) (s : ℤ) :
    lowerSpace μ D (partitionRow lam) s ≤ partitionOutput lam μ D s ∧
    partitionOutput lam μ D s ≤ lowerSpace μ D (partitionRow lam) (s+1) :=
  ⟨lowerSpace_le_output _ _ _ _ _ _, output_le_lowerSpace _ _ _ _ _ _⟩

/-- The rank and the dimension difference in (78). -/
theorem partitionOutput_rank (lam μ : Nat.Partition n) (D : Finset (Fin n)) {s d : ℤ}
    (hs : s = (n.choose 2 : ℤ) - d) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    finrank (ColorField n) (partitionOutput lam μ D s) -
      finrank (ColorField n) (lowerSpace μ D (partitionRow lam) s) =
      finrank (ColorField n) (LinearMap.range
        (partitionSortingMap lam (tau n) (firstGraded μ D d))) :=
  sortingRank_difference μ D (rows_total lam) _ _ hs

/-- Count the new last positions using exactly the same map. -/
theorem partitionOutput_count (lam μ : Nat.Partition n) (D : Finset (Fin n)) {s d : ℤ}
    (hs : s = (n.choose 2 : ℤ) - d) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    ((outputLast μ D (partitionRow lam) (partitionRow lam.conjugate)
      (sortingSteps lam) s).filter (fun w => (fillingDegree μ w.val.val : ℤ) = d)).card =
      finrank (ColorField n) (LinearMap.range
        (partitionSortingMap lam (tau n) (firstGraded μ D d))) :=
  sortingRank_count μ D (rows_total lam) _ _ hs

end LeanSF.QtKostka
