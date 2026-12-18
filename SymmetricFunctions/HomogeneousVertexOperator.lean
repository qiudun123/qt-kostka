module

public import SymmetricFunctions.VertexOperator
public import SymmetricFunctions.PartitionBasis

/-! Actual graded maps for every integer vertex mode, including negative output degree annihilation. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def homogeneousVertexOperator (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (k : ℤ) (n : ℕ) :
    homogeneousSubmodule R n →ₗ[R] homogeneousSubmodule R ((n : ℤ) + k).toNat :=
  ((vertexOperator R a k).comp (homogeneousSubmodule R n).subtype).codRestrict
    (homogeneousSubmodule R ((n : ℤ) + k).toNat) (fun f => vertexOperator_isHomogeneous R a k f.property)

theorem homogeneousVertexOperator_coe (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (k : ℤ) (n : ℕ) (f : homogeneousSubmodule R n) :
    (homogeneousVertexOperator R a k n f).val = vertexOperator R a k f.val := rfl

theorem homogeneousVertexOperator_eq_zero (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (k : ℤ) (n : ℕ) (hnk : (n : ℤ) + k < 0) : homogeneousVertexOperator R a k n = 0 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  exact vertexOperator_eq_zero_of_degree_lt R a k f.property hnk

end LeanSF.SymmetricFunction
