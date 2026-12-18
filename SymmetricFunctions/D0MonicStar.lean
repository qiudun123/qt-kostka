module

public import SymmetricFunctions.D0MonicEigenbasis
public import SymmetricFunctions.D0EigenbasisStar
import all Mathlib.RingTheory.OreLocalization.Basic

/-! Actual star orthogonality and nonzero norms in the unique leading-coordinate normalization. -/

public section

namespace LeanSF.CoefficientField

theorem D0MonicEigenbasis_star_orthogonal (n : ℕ) (μ ν : Nat.Partition n) (hμν : μ ≠ ν) :
    starPairing n (D0MonicEigenbasis n μ) (D0MonicEigenbasis n ν) = 0 := by
  with_unfolding_all
    simp only [D0MonicEigenbasis_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      D0PartitionEigenbasis_starPairing_orthogonal n μ ν hμν, mul_zero]

noncomputable def D0MonicEigenNorm (n : ℕ) (μ : Nat.Partition n) : RationalFunction :=
  starPairing n (D0MonicEigenbasis n μ) (D0MonicEigenbasis n μ)

theorem D0MonicEigenNorm_eq (n : ℕ) (μ : Nat.Partition n) :
    D0MonicEigenNorm n μ =
      (((parameterCompleteBasis 0 n).repr (D0PartitionEigenbasis n μ) μ)⁻¹) ^ 2 *
        D0PartitionEigenNorm n μ := by
  with_unfolding_all
    simp only [D0MonicEigenNorm, D0MonicEigenbasis_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, D0PartitionEigenbasis_starPairing, ite_true]
    ring

theorem D0MonicEigenNorm_ne_zero (n : ℕ) (μ : Nat.Partition n) : D0MonicEigenNorm n μ ≠ 0 := by
  rw [D0MonicEigenNorm_eq]
  exact mul_ne_zero
    (pow_ne_zero _ (inv_ne_zero (D0PartitionEigenbasis_parameterComplete_leading_ne_zero n μ)))
    (D0PartitionEigenNorm_ne_zero n μ)

theorem D0MonicEigenbasis_starPairing (n : ℕ) (μ ν : Nat.Partition n) :
    starPairing n (D0MonicEigenbasis n μ) (D0MonicEigenbasis n ν) =
      if μ = ν then D0MonicEigenNorm n μ else 0 := by
  classical
  split_ifs with h
  · subst ν
    rfl
  · exact D0MonicEigenbasis_star_orthogonal n μ ν h

end LeanSF.CoefficientField
