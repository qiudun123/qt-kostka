module

public import Papers.QtKostka.GradedInvariant
public import Papers.QtKostka.InvariantDimension

/-!
# Counting the fixed classes in the actual graded module

The result concerns the quotient representation of the original F
filtration. No character formula or decomposition assumption is required
for the word count of its invariant subspace.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Module
open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ}

/-- Identifying the fixed-space definition at the level of the algebra action. -/
theorem firstLayerInvariants_eq (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℤ)
    (α : Fin k → ℕ) :
    moduleInvariants α (tau n) (firstLayerAction μ D d) =
      fixedSpace α (tau n) (layerGenerators (firstSpace_stable μ D d)
        (firstSpace_stable μ D (d-1))) := by
  simp only [moduleInvariants, firstLayerAction, layerAction_generator, fixedSpace]

/-- The dimension identity at the quotient in the proof of (62). -/
theorem finrank_firstLayerInvariants_add (μ : Nat.Partition n) (D : Finset (Fin n))
    (d : ℤ) (α : Fin k → ℕ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    finrank (ColorField n) (moduleInvariants α (tau n) (firstLayerAction μ D d)) +
      finrank (ColorField n) (invariantFirst μ (d-1) D α) =
      finrank (ColorField n) (invariantFirst μ d D α) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  rw [firstLayerInvariants_eq]
  exact finrank_fixedLayer α (fiberOperator_relations μ D false) (firstSpace_stable μ D d)
    (firstSpace_stable μ D (d-1)) (firstSpace_mono μ D (show d-1 ≤ d by omega))

/-- The dimension of the fixed classes is the number of words of exactly this degree. -/
theorem finrank_firstLayerInvariants (μ : Nat.Partition n) (D : Finset (Fin n))
    (d : ℕ) (hα : IsWeakComposition n α) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    finrank (ColorField n) (moduleInvariants α (tau n) (firstLayerAction μ D d)) =
      (exactContent μ d D α).card :=
  Nat.add_right_cancel ((finrank_firstLayerInvariants_add μ D d α).trans
    (finrank_invariantFirst_step μ D hα d).symm)

/-- The same equality written as the difference of the two fixed dimensions. -/
theorem finrank_firstLayerInvariants_sub (μ : Nat.Partition n) (D : Finset (Fin n))
    (d : ℤ) (α : Fin k → ℕ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    finrank (ColorField n) (moduleInvariants α (tau n) (firstLayerAction μ D d)) =
      finrank (ColorField n) (invariantFirst μ d D α) -
        finrank (ColorField n) (invariantFirst μ (d-1) D α) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  rw [← finrank_firstLayerInvariants_add μ D d α, Nat.add_sub_cancel]

end LeanSF.QtKostka
