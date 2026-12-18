module

public import Papers.QtKostka.NegativeCoefficients

/-!
# Reading the scaled Schur flags from signed monomials

The complete-to-monomial test is triangular with unit diagonal
up to sign. Apply the existing finite partially ordered matrix lemma,
then the existing comparison of complete and Schur flags.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n} {μ ν : Nat.Partition n}

/-- A monomial support test for the actual scaled Schur condition. -/
theorem signed_monomial_support (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n)
    (h : ∀ ρ, (specialize RationalFunction n (negativeAlphabet RationalFunction f.val)).val.coeff
        (alphabetExponent (rowVector ρ)) ≠ 0 → partitionDominanceLE ρ μ.conjugate) :
    ∀ ν, (schurBasis RationalFunction n).repr f ν ≠ 0 → partitionDominanceLE μ ν := by
  apply schur_support_of_complete_support
  let _ : PartialOrder (Nat.Partition n) := partitionDominanceOrder n
  have hA : ∀ i j, signedBlockTest n i j ≠ 0 → partitionDominanceLE j i := by
    intro i j hij
    apply blockTest_support
    intro he
    exact hij (by rw [signedBlockTest, he, Nat.cast_zero, mul_zero])
  have hd : ∀ i, IsUnit (signedBlockTest n i i) := by
    intro i
    rw [signedBlockTest, blockTest_self, Nat.cast_one, mul_one]
    exact isUnit_one.neg.pow _
  apply posetTriangular_reflects_upper_support (signedBlockTest n) hA hd
    {ν | partitionDominanceLE μ ν} (fun _ _ h₁ h₂ => partitionDominanceLE_trans h₁ h₂)
    (fun lam => (completeBasis RationalFunction n).repr f lam)
  intro ν hν
  rw [← testNegative_eq_mulVec] at hν
  exact (partitionDominanceLE_conjugate_iff μ ν).mpr (h ν.conjugate hν)

/-- Evaluation on the virtual alphabet X times a parameter minus X. -/
noncomputable def differenceTest (i : Fin 2) (f : Symmetric) : Symmetric :=
  negativeAlphabet RationalFunction (oneMinusParameter i f)

/-- The factor on a power sum is the corresponding power of the parameter minus one. -/
theorem differenceTest_powerSum (i : Fin 2) (k : ℕ+) :
    differenceTest i (powerSum RationalFunction k) =
      (parameter i ^ (k : ℕ) - 1) • powerSum RationalFunction k := by
  rw [differenceTest, oneMinusParameter_powerSum, map_smul, negativeAlphabet_powerSum, smul_smul,
    mul_neg_one, neg_sub]

/-- Transfer from a signed monomial bound to the parameter-scaled Schur flag. -/
theorem scaled_schur_support (i : Fin 2) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n)
    (h : ∀ ρ, (specialize RationalFunction n (differenceTest i f.val)).val.coeff
      (alphabetExponent (rowVector ρ)) ≠ 0 → partitionDominanceLE ρ μ.conjugate) :
    ∀ ν, (schurBasis RationalFunction n).repr
      (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit i) n f) ν ≠ 0 →
      partitionDominanceLE μ ν :=
  signed_monomial_support μ _ h

end LeanSF.QtKostka
