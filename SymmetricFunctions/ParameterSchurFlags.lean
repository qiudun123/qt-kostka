module

public import SymmetricFunctions.ParameterCompleteBasis
public import SymmetricFunctions.SchurDominance
import all Mathlib.RingTheory.OreLocalization.Basic

/-! For arbitrary actual homogeneous functions, divided-complete flags are exactly the Schur flags after the genuine parameter scaling; the principal coordinates agree. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem parameterComplete_schur_support_iff (i : Fin 2) (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) :
    (∀ ν, (parameterCompleteBasis i n).repr f ν ≠ 0 → partitionDominanceLE μ ν) ↔
      (∀ ν, (schurBasis RationalFunction n).repr
        (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit i) n f) ν ≠ 0 →
          partitionDominanceLE μ ν) := by
  rw [parameterCompleteBasis_repr]
  exact (schur_complete_support_iff RationalFunction n μ _).symm

theorem parameterComplete_schur_leading_eq (i : Fin 2) (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n)
    (hf : ∀ ν, (parameterCompleteBasis i n).repr f ν ≠ 0 → partitionDominanceLE μ ν) :
    (parameterCompleteBasis i n).repr f μ =
      (schurBasis RationalFunction n).repr
        (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit i) n f) μ := by
  rw [parameterCompleteBasis_repr]
  apply complete_schur_leading_eq RationalFunction n μ
  simpa only [parameterCompleteBasis_repr] using hf

end LeanSF.CoefficientField
