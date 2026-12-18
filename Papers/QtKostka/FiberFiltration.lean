module

public import Papers.QtKostka.DegreeSeries

/-!
# Filtration and stability on a descent fiber

All maps below refer to the original restricted spaces of polynomial
functions. The integer indexing retains the step immediately below zero,
as needed on the bottom graded piece.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace

variable {n k : ℕ}

/-- The unrestricted polynomial functions are filtered by degree. -/
theorem fillingSpace_mono (μ : Nat.Partition n) : Monotone (fillingSpace μ) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact polynomialFunctions_mono (readingValues μ)

/-- Degree inclusions descend to the spaces F. -/
theorem firstSpace_mono (μ : Nat.Partition n) (D : Finset (Fin n)) :
    Monotone (fun d => firstSpace μ d D) := by
  intro d e h f hf
  obtain ⟨F, hp, hv, he⟩ := mem_firstSpace.mp hf
  exact mem_firstSpace.mpr ⟨F, fillingSpace_mono μ h hp, hv, he⟩

/-- Degree inclusions descend to the spaces G. -/
theorem lastSpace_mono (μ : Nat.Partition n) (D : Finset (Fin n)) :
    Monotone (fun d => lastSpace μ d D) := by
  intro d e h g hg
  obtain ⟨G, hp, hv, he⟩ := mem_lastSpace.mp hg
  exact mem_lastSpace.mpr ⟨G, fillingSpace_mono μ h hp, hv, he⟩

/-- The action by S preserves every F. -/
theorem firstSpace_stable (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℤ) :
    GeneratorStable (fiberOperator μ D false) (firstSpace μ d D) :=
  fun i _ h => fiberOperator_mem_first i h

/-- The action by the opposite generators preserves every G. -/
theorem lastSpace_stable (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℤ) :
    GeneratorStable (fiberOperator μ D true) (lastSpace μ d D) :=
  fun i _ h => fiberOperator_mem_last i h

/-- The invariants of the filtered pieces form an increasing family. -/
theorem invariantFirst_mono (μ : Nat.Partition n) (D : Finset (Fin n)) (α : Fin k → ℕ) :
    Monotone (fun d => invariantFirst μ d D α) := by
  intro d e h f hf
  obtain ⟨hp, hv⟩ := mem_blockInvariants.mp hf
  exact mem_blockInvariants.mpr ⟨firstSpace_mono μ D h hp, hv⟩

/-- Reindexed orthogonality for the L spaces, including both endpoints. -/
theorem lastSpace_dual (μ : Nat.Partition n) (D : Finset (Fin n)) (s : ℤ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    orthogonal (lastSpace μ (s-1) D) = firstSpace μ ((n.choose 2 : ℤ) - s) D := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have h := firstSpace_dual μ D ((n.choose 2 : ℤ) - s)
  rw [sub_sub_cancel] at h
  dsimp only
  rw [← h, orthogonal_orthogonal]

end LeanSF.QtKostka
