module

public import SymmetricFunctions.ModifiedMacdonaldBasis
public import SymmetricFunctions.D0MonicStar
import all Mathlib.RingTheory.OreLocalization.Basic

/-! The actual classical modified Macdonald basis is star orthogonal with nonzero actual norms. No identification with an unproved hook product is assumed. -/

public section

namespace LeanSF.CoefficientField

theorem modifiedMacdonaldBasis_star_orthogonal (n : ℕ) (μ ν : Nat.Partition n) (hμν : μ ≠ ν) :
    starPairing n (modifiedMacdonaldBasis n μ) (modifiedMacdonaldBasis n ν) = 0 := by
  with_unfolding_all
    simp only [modifiedMacdonaldBasis_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      D0MonicEigenbasis_star_orthogonal n μ ν hμν, mul_zero]

@[expose] noncomputable def modifiedMacdonaldStarNorm (n : ℕ) (μ : Nat.Partition n) : RationalFunction :=
  starPairing n (modifiedMacdonaldBasis n μ) (modifiedMacdonaldBasis n μ)

theorem modifiedMacdonaldStarNorm_eq (n : ℕ) (μ : Nat.Partition n) :
    modifiedMacdonaldStarNorm n μ =
      ((macdonaldNormalization n (D0MonicEigenbasis n μ))⁻¹) ^ 2 * D0MonicEigenNorm n μ := by
  with_unfolding_all
    simp only [modifiedMacdonaldStarNorm, modifiedMacdonaldBasis_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, D0MonicEigenbasis_starPairing, ite_true]
    ring

theorem modifiedMacdonaldStarNorm_ne_zero (n : ℕ) (μ : Nat.Partition n) :
    modifiedMacdonaldStarNorm n μ ≠ 0 := by
  rw [modifiedMacdonaldStarNorm_eq]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (macdonaldNormalization_monic_ne_zero n μ)))
    (D0MonicEigenNorm_ne_zero n μ)

theorem modifiedMacdonaldBasis_starPairing (n : ℕ) (μ ν : Nat.Partition n) :
    starPairing n (modifiedMacdonaldBasis n μ) (modifiedMacdonaldBasis n ν) =
      if μ = ν then modifiedMacdonaldStarNorm n μ else 0 := by
  classical
  split_ifs with h
  · subst ν
    rfl
  · exact modifiedMacdonaldBasis_star_orthogonal n μ ν h

theorem modifiedMacdonald_starForm_same_degree (n : ℕ) (μ ν : Nat.Partition n) :
    starForm (modifiedMacdonald μ) (modifiedMacdonald ν) =
      if μ = ν then modifiedMacdonaldStarNorm n μ else 0 := by
  rw [modifiedMacdonald, modifiedMacdonald, starForm_homogeneous,
    modifiedMacdonaldBasis_starPairing]

theorem modifiedMacdonald_starForm_different_degree {m n : ℕ} (hmn : m ≠ n)
    (μ : Nat.Partition m) (ν : Nat.Partition n) :
    starForm (modifiedMacdonald μ) (modifiedMacdonald ν) = 0 :=
  starForm_homogeneous_orthogonal hmn (modifiedMacdonaldBasis m μ) (modifiedMacdonaldBasis n ν)

end LeanSF.CoefficientField
