module

public import SymmetricFunctions.HallSchurCoefficient

/-! Actual Jacobi–Trudi Schur functions are Hall orthonormal. -/

@[expose] public section

open Module

namespace LeanSF.SymmetricFunction

theorem hallForm_schur_schur (R : Type*) [CommRing R] [Algebra ℚ R]
    {n : ℕ} (μ ν : Nat.Partition n) :
    hallForm R (schur R μ) (schur R ν) = if μ = ν then 1 else 0 := by
  classical
  let N := max (partitionLength μ) (partitionLength ν)
  have hμ : partitionLength μ ≤ N := le_max_left _ _
  have hν : partitionLength ν ≤ N := le_max_right _ _
  rw [hallForm_schur_eq_alternant_coefficient R μ N hμ,
    specialize_schur_mul_staircaseAlternant R ν N hν]
  change ((AlphabetSeries.powerAlternantMatrix
    (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R)
    (partitionAlternantExponent ν N)).det).coeff
      (alphabetExponent (partitionAlternantExponent μ N)) = _
  rw [AlphabetSeries.coeff_powerAlternant_strictAnti R _ _
    (partitionAlternantExponent_strictAnti ν N) (partitionAlternantExponent_strictAnti μ N)]
  have he : partitionAlternantExponent μ N = partitionAlternantExponent ν N ↔ μ = ν :=
    ⟨partitionAlternantExponent_injective μ ν hμ hν, fun h => by rw [h]⟩
  simp only [he]

theorem hallForm_schur_eq_schurCoeff (R : Type*) [CommRing R] [Algebra ℚ R]
    (n : ℕ) (μ : Nat.Partition n) (f : homogeneousSubmodule R n) :
    hallForm R (schur R μ) f.val = (schurBasis R n).repr f μ := by
  classical
  have heq : (hallForm R (schur R μ)).comp (homogeneousSubmodule R n).subtype =
      (schurBasis R n).coord μ := by
    apply (schurBasis R n).ext
    intro ν
    rw [LinearMap.comp_apply, Submodule.subtype_apply, schurBasis_coe,
      hallForm_schur_schur, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    simp only [eq_comm]
  exact DFunLike.congr_fun heq f

end LeanSF.SymmetricFunction

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem hallPairing_schurBasis (n : ℕ) (μ ν : Nat.Partition n) :
    hallPairing n (schurBasis RationalFunction n μ) (schurBasis RationalFunction n ν) =
      if μ = ν then 1 else 0 := by
  rw [← hallForm_homogeneous, schurBasis_coe, schurBasis_coe, hallForm_schur_schur]

theorem hallPairing_schurBasis_eq_schurCoeff (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) :
    hallPairing n (schurBasis RationalFunction n μ) f = (schurBasis RationalFunction n).repr f μ := by
  rw [← hallForm_homogeneous, schurBasis_coe]
  exact hallForm_schur_eq_schurCoeff RationalFunction n μ f

end LeanSF.CoefficientField
