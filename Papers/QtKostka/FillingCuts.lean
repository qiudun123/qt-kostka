module

public import Papers.QtKostka.SignedSupport

/-!
# Reading ordinary fundamental coefficients on a large alphabet

For degree n it suffices to use n variables. Evaluate at the monomials
given by the run words and use the same subset unitriangular matrix
as in the signed coefficient test. This separates the two choices of
ordering on the doubled alphabet from the unspecialized coefficients.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField FundamentalWords FundamentalPolynomials
open SignedAlphabet FundamentalShuffle FundamentalSymmetricCompatibility
open scoped Classical
open scoped Matrix

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {A : Type}

/-- Uniqueness of the cut coefficients used in the two ordered alphabets. -/
theorem fillingCuts_injective (h : n ≤ k) : Function.Injective (ordinaryRealize k n) := by
  let Z : Matrix (Cuts n) (Cuts n) RationalFunction := fun S T => if S ⊆ T then 1 else 0
  have hd : Z.det = 1 := by
    apply SubsetUnitriangular.det_eq_one
    · intro S T hST
      exact ite_eq_right hST
    · intro S
      exact ite_eq_left (Finset.Subset.refl S)
  have hi : Function.Injective Z.transpose.mulVec := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_transpose, hd]
    exact isUnit_one
  intro c d he
  apply hi
  funext T
  have hc := congrArg (fun p : MvPolynomial (Fin k) RationalFunction =>
    p.coeff (runExponent h T)) he
  have hz (x : Cuts n) : Z.transpose T x = if x ⊆ T then 1 else 0 := rfl
  simpa only [ordinaryRealize_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    smul_eq_mul, Matrix.mulVec, dotProduct, hz,
    coeff_fundamental_runExponent, mul_comm] using! hc

/-- The value of a word in the actual signed alphabet with arbitrary weights. -/
noncomputable def orderedRealize [Fintype A] [LinearOrder A]
    (W : Letter A → MvPolynomial (Fin k) RationalFunction) (n : ℕ) :
    (Cuts n → RationalFunction) →ₗ[RationalFunction] MvPolynomial (Fin k) RationalFunction where
  toFun c := ∑ S, c S • weightedFundamental W n S
  map_add' c d := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by simp only [Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum, RingHom.id_apply]

/-- A single cut has its usual weighted fundamental value. -/
theorem orderedRealize_single [Fintype A] [LinearOrder A]
    (W : Letter A → MvPolynomial (Fin k) RationalFunction) (n : ℕ) (S : Cuts n) :
    orderedRealize W n (Pi.single S 1) = weightedFundamental W n S := by
  simp [orderedRealize, Pi.single_apply]

/-- Multiplication uses exactly the existing shuffle coefficients, regardless of order. -/
theorem orderedRealize_shuffle [Fintype A] [LinearOrder A] {m : ℕ}
    (W : Letter A → MvPolynomial (Fin k) RationalFunction)
    (c : Cuts m → RationalFunction) (d : Cuts n → RationalFunction) :
    orderedRealize W (m+n) (shuffleCoefficients RationalFunction c d) =
      orderedRealize W m c * orderedRealize W n d := by
  simp only [shuffleCoefficients, map_sum, map_smul, orderedRealize_single]
  change _ = (∑ S, c S • weightedFundamental W m S) *
    ∑ T, d T • weightedFundamental W n T
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro T _
  rw [smul_mul_smul_comm]
  have he := weightedFundamental_mul W (cutPermutation S) (cutPermutation T)
  rw [ascents_cutPermutation, ascents_cutPermutation] at he
  rw [he, Finset.smul_sum]

end LeanSF.QtKostka
