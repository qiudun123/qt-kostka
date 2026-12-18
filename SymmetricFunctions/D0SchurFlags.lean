module

public import SymmetricFunctions.D0ConjugateCoordinates
public import SymmetricFunctions.SchurDominance
import all Mathlib.RingTheory.OreLocalization.Basic

/-! Both actual parameter-scaled D0 eigenvectors satisfy the Schur dominance flags, with the conjugate t-label and proved leading-coordinate data. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem D0MonicEigenbasis_q_schur_support (n : ℕ) (μ ν : Nat.Partition n)
    (hν : (schurBasis RationalFunction n).repr
      (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 0) n
        (D0MonicEigenbasis n μ)) ν ≠ 0) : partitionDominanceLE μ ν :=
  schur_support_of_complete_support RationalFunction n μ _
    (fun ξ hξ => D0MonicEigenbasis_q_scaled_complete_support n μ ξ hξ) ν hν

theorem D0MonicEigenbasis_t_schur_support (n : ℕ) (μ ν : Nat.Partition n)
    (hν : (schurBasis RationalFunction n).repr
      (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 1) n
        (D0MonicEigenbasis n μ)) ν ≠ 0) : partitionDominanceLE μ.conjugate ν :=
  schur_support_of_complete_support RationalFunction n μ.conjugate _
    (fun ξ hξ => D0MonicEigenbasis_t_scaled_complete_support n μ ξ hξ) ν hν

theorem D0MonicEigenbasis_q_schur_leading (n : ℕ) (μ : Nat.Partition n) :
    (schurBasis RationalFunction n).repr
      (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 0) n
        (D0MonicEigenbasis n μ)) μ = 1 := by
  with_unfolding_all
    calc
      _ = (completeBasis RationalFunction n).repr
          (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 0) n
            (D0MonicEigenbasis n μ)) μ :=
        (complete_schur_leading_eq RationalFunction n μ _
          (fun ξ hξ => D0MonicEigenbasis_q_scaled_complete_support n μ ξ hξ)).symm
      _ = 1 := by
        simpa only [parameterCompleteBasis_repr] using D0MonicEigenbasis_leading n μ

theorem D0MonicEigenbasis_t_schur_leading_ne_zero (n : ℕ) (μ : Nat.Partition n) :
    (schurBasis RationalFunction n).repr
      (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 1) n
        (D0MonicEigenbasis n μ)) μ.conjugate ≠ 0 := by
  with_unfolding_all
    rw [← complete_schur_leading_eq RationalFunction n μ.conjugate _
      (fun ξ hξ => D0MonicEigenbasis_t_scaled_complete_support n μ ξ hξ)]
    simpa only [parameterCompleteBasis_repr] using D0MonicEigenbasis_t_leading_ne_zero n μ

theorem D0MonicEigenbasis_q_schur_expansion (n : ℕ) (μ : Nat.Partition n) :
    (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 0) n
      (D0MonicEigenbasis n μ)).val =
      ∑ ν : Nat.Partition n with partitionDominanceLE μ ν,
        (schurBasis RationalFunction n).repr
          (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 0) n
            (D0MonicEigenbasis n μ)) ν • schur RationalFunction ν :=
  eq_sum_schur_dominating RationalFunction n μ _ (fun ν hν => D0MonicEigenbasis_q_schur_support n μ ν hν)

theorem D0MonicEigenbasis_t_schur_expansion (n : ℕ) (μ : Nat.Partition n) :
    (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 1) n
      (D0MonicEigenbasis n μ)).val =
      ∑ ν : Nat.Partition n with partitionDominanceLE μ.conjugate ν,
        (schurBasis RationalFunction n).repr
          (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 1) n
            (D0MonicEigenbasis n μ)) ν • schur RationalFunction ν :=
  eq_sum_schur_dominating RationalFunction n μ.conjugate _
    (fun ν hν => D0MonicEigenbasis_t_schur_support n μ ν hν)

end LeanSF.CoefficientField
