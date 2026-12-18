module

public import SymmetricFunctions.MacdonaldD0Diagonal
public import SymmetricFunctions.PosetTriangularCharpoly
public import SymmetricFunctions.D0SpectralOperator
import all Mathlib.RingTheory.OreLocalization.Basic

/-! The actual homogeneous D0 characteristic polynomial has exactly the identified Young-diagram factors, so these and only these scalars are its eigenvalues. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem macdonaldDParameterMatrix_zero_charpoly (n : ℕ) :
    (macdonaldDParameterMatrix (0 : Fin 2) 0 n).charpoly =
      ∏ μ : Nat.Partition n, (Polynomial.X - Polynomial.C (partitionCandidateEigenvalue μ)) := by
  let : PartialOrder (Nat.Partition n) := partitionDominanceOrder n
  let A : Matrix (Nat.Partition n) (Nat.Partition n) RationalFunction := macdonaldDParameterMatrix (0 : Fin 2) 0 n
  have h := charpoly_eq_prod_of_poset_support A (by
    intro μ ν hμν
    change partitionDominanceLE ν μ
    exact macdonaldDParameterMatrix_dominance 0 n μ ν hμν)
  change A.charpoly = _
  rw [h]
  apply Finset.prod_congr rfl
  intro μ _
  change Polynomial.X - Polynomial.C (macdonaldDParameterMatrix 0 0 n μ μ) = _
  rw [macdonaldDParameterMatrix_zero_diagonal n μ]

theorem D0SpectralEnd_charpoly (n : ℕ) :
    (D0SpectralEnd n).charpoly =
      ∏ μ : Nat.Partition n, (Polynomial.X - Polynomial.C (partitionCandidateEigenvalue μ)) := by
  with_unfolding_all
    have hlin : D0SpectralEnd n = macdonaldDHomogeneous 0 n := by
      apply LinearMap.ext
      intro f
      rw [D0SpectralEnd_apply]
      exact DFunLike.congr_fun (D0Homogeneous_eq_macdonaldDHomogeneous n) f
    have hm : LinearMap.toMatrix (parameterCompleteBasis 0 n) (parameterCompleteBasis 0 n)
        (D0SpectralEnd n) = macdonaldDParameterMatrix 0 0 n := by
      rw [hlin]
      rfl
    rw [← LinearMap.charpoly_toMatrix (D0SpectralEnd n) (parameterCompleteBasis 0 n), hm]
    exact macdonaldDParameterMatrix_zero_charpoly n

theorem D0SpectralEnd_hasEigenvalue_iff (n : ℕ) (c : RationalFunction) :
    (D0SpectralEnd n).HasEigenvalue c ↔ ∃ μ : Nat.Partition n, partitionCandidateEigenvalue μ = c := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, D0SpectralEnd_charpoly]
  simp only [Polynomial.IsRoot, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  exact exists_congr (fun _ => eq_comm)

theorem D0SpectralEnd_hasEigenvalue (n : ℕ) (μ : Nat.Partition n) :
    (D0SpectralEnd n).HasEigenvalue (partitionCandidateEigenvalue μ) :=
  (D0SpectralEnd_hasEigenvalue_iff n _).mpr ⟨μ, rfl⟩

end LeanSF.CoefficientField
