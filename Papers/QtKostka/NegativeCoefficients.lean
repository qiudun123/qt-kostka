module

public import Papers.QtKostka.BlockTest

/-!
# Virtual negation of the complete basis in the monomial tests

Read the signed monomial at the conjugate index. Its coefficient
is the product of a common sign and the actual count of strictly
increasing blocks. We work in the independent parameter field.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n} {μ ν : Nat.Partition n}

/-- Linear evaluation at a padded monomial on the homogeneous component. -/
noncomputable def testNegative (ν : Nat.Partition n) :
    homogeneousSubmodule RationalFunction n →ₗ[RationalFunction] RationalFunction :=
  let φ := (MvPolynomial.symmetricSubalgebra (Fin n) RationalFunction).val.comp
    ((specialize RationalFunction n).comp (negativeAlphabet RationalFunction))
  (MvPolynomial.lcoeff RationalFunction (alphabetExponent (rowVector ν.conjugate))).comp
    (φ.toLinearMap.comp (homogeneousSubmodule RationalFunction n).subtype)

/-- Read off the coefficient after specialization and virtual negation. -/
theorem testNegative_apply (ν : Nat.Partition n) (f : homogeneousSubmodule RationalFunction n) :
    testNegative ν f =
      (specialize RationalFunction n (negativeAlphabet RationalFunction f.val)).val.coeff
        (alphabetExponent (rowVector ν.conjugate)) := rfl

/-- The matrix in the test has a uniform invertible sign in degree n. -/
noncomputable def signedBlockTest (n : ℕ) :
    Matrix (Nat.Partition n) (Nat.Partition n) RationalFunction :=
  fun ν lam => (-1 : RationalFunction) ^ n * blockTest n ν lam

/-- The matrix entries come from the actual complete basis vectors. -/
theorem testNegative_complete (ν lam : Nat.Partition n) :
    testNegative ν (completeBasis RationalFunction n lam) = signedBlockTest n ν lam := by
  rw [testNegative_apply, completeBasis_eq_product, negativeAlphabet_of_isHomogeneous _
    (completeProduct_isHomogeneous _ _), completeProduct_eq_prod_rows, map_prod]
  simp only [omega_complete]
  let φ := (MvPolynomial.symmetricSubalgebra (Fin n) RationalFunction).val.comp
    (specialize RationalFunction n)
  change (φ ((-1 : RationalFunction)^n • ∏ i, elementary RationalFunction (partitionRow lam i))).coeff _ = _
  rw [map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
  exact congrArg ((-1 : RationalFunction)^n * ·)
    (coeff_prod_elementary RationalFunction (rows_total lam) (rowVector ν.conjugate))

/-- Triangular linear system on all the complete coordinates. -/
theorem testNegative_eq_mulVec (ν : Nat.Partition n) (f : homogeneousSubmodule RationalFunction n) :
    testNegative ν f =
      (signedBlockTest n *ᵥ (fun lam => (completeBasis RationalFunction n).repr f lam)) ν := by
  conv_lhs => rw [← (completeBasis RationalFunction n).sum_repr f, map_sum]
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro lam _
  rw [map_smul, testNegative_complete, smul_eq_mul, mul_comm]

end LeanSF.QtKostka
