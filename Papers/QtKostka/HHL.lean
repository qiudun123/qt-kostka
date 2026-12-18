module

public import Papers.QtKostka.QFlag
public import Papers.QtKostka.TFlag

/-!
# The filling formula for the normalized modified Macdonald basis

The sign changes give the two parameter conditions separately.
Together with evaluation at one, these characterize the existing
basis. This compares a filling sum to the independently constructed
modified Macdonald polynomial.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n} {μ ν : Nat.Partition n}

/-- The two actual Schur support conditions, for every partition including the empty one. -/
theorem filling_schurConditions (μ : Nat.Partition n) :
    D0SchurConditions n μ (fillingFunction q t μ) :=
  ⟨filling_q_flag μ, filling_t_flag μ⟩

/-- Identification with the normalized basis in the homogeneous submodule. -/
theorem fillingFunction_eq_basis (μ : Nat.Partition n) :
    fillingFunction q t μ = modifiedMacdonaldBasis n μ :=
  Subtype.ext (modifiedMacdonald_unique n μ (fillingFunction q t μ)
    ⟨filling_schurConditions μ, oneAlphabet_fillingFunction q t μ⟩)

/-- Equation (19) with the original lower and upper bounds, in stable degree n. -/
theorem modifiedMacdonald_refined (μ : Nat.Partition n) :
    modifiedMacdonaldBasis n μ =
      ∑ D ∈ (descentDomain μ).powerset, ∑ d ∈ Finset.Icc (degreeShift μ D) (n.choose 2),
        (q ^ (d - degreeShift μ D) * t ^ majorShift μ D) •
          refinedFunction RationalFunction μ D d :=
  (fillingFunction_eq_basis μ).symm

/-- Equation (2) in every alphabet, with no lower bound on its size. -/
theorem hhl (μ : Nat.Partition n) (k : ℕ) :
    (specialize RationalFunction k (modifiedMacdonald μ)).val =
      ∑ w : Fin n → Fin k, (q ^ inversion μ w * t ^ majorIndex μ w) •
        ∏ j, MvPolynomial.X (w j) := by
  change (specialize RationalFunction k (modifiedMacdonaldBasis n μ).val).val =
    fillingPolynomial q t μ k
  rw [← fillingFunction_eq_basis, specialize_fillingFunction]

end LeanSF.QtKostka
