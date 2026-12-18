module

public import Papers.QtKostka.UniversalSorting
public import Papers.QtKostka.RefinedStable

/-!
# A Schur coordinate as the rank difference

The graded action is the action on the actual successive quotient.
The inclusion of the smaller space into the output is retained together
with the additive dimension formula, so no truncation is needed.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke Module SymmetricFunction
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}

/-- Agreement of the algebra and generator presentations on the graded module. -/
theorem firstLayer_generators (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℤ) :
    (fun i => firstLayerAction μ D d (generator n (tau n) i)) = firstGraded μ D d :=
  funext fun i => layerAction_generator _ _ _ i

/-- The actual graded rank is the corresponding Specht multiplicity. -/
theorem partitionSortingMap_multiplicity (lam μ : Nat.Partition n) (D : Finset (Fin n))
    (d : ℤ) :
    finrank (ColorField n) (LinearMap.range
      (partitionSortingMap lam (tau n) (firstGraded μ D d))) =
        spechtMultiplicity (firstLayerAction μ D d) lam := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  rw [← firstLayer_generators]
  exact rank_eq_spechtMultiplicity _ _

/-- The rank read as an integral Schur coefficient in any coefficient ring. -/
theorem partitionSortingMap_schur (R : Type*) [CommRing R] (lam μ : Nat.Partition n)
    (D : Finset (Fin n)) (d : ℕ) :
    (finrank (ColorField n) (LinearMap.range
      (partitionSortingMap lam (tau n) (firstGraded μ D d))) : R) =
        (schurBasis R n).repr (refinedFunction R μ D d) lam := by
  rw [partitionSortingMap_multiplicity, refinedFunction_repr]

/-- Theorem 5.7 with the inclusions, the dimension difference, the actual rank
and the Schur coordinate of the filling sum. -/
def RankDifference : Prop :=
  ∀ (n : ℕ) (lam μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℕ) (s : ℤ),
    s = (n.choose 2 : ℤ) - d →
    lowerSpace μ D (partitionRow lam) s ≤ partitionOutput lam μ D s ∧
    partitionOutput lam μ D s ≤ lowerSpace μ D (partitionRow lam) (s+1) ∧
    finrank (ColorField n) (partitionOutput lam μ D s) -
      finrank (ColorField n) (lowerSpace μ D (partitionRow lam) s) =
      finrank (ColorField n) (LinearMap.range
        (partitionSortingMap lam (tau n) (firstGraded μ D d))) ∧
    (finrank (ColorField n) (LinearMap.range
      (partitionSortingMap lam (tau n) (firstGraded μ D d))) : ℤ) =
        (schurBasis ℤ n).repr (refinedFunction ℤ μ D d) lam

/-- Equation (78) and the two containment statements. -/
theorem rankDifference : RankDifference := by
  intro n lam μ D d s hs
  obtain ⟨hl,hu⟩ := partitionOutput_bounds lam μ D s
  exact ⟨hl, hu, partitionOutput_rank lam μ D hs, partitionSortingMap_schur ℤ lam μ D d⟩

end LeanSF.QtKostka
