module

import SymmetricFunctions.Core.Algebra
import SymmetricFunctions.Core.Bases
import SymmetricFunctions.Core.Hall
import SymmetricFunctions.Core.Macdonald
import SymmetricFunctions.Models.SignedAlphabets

open LeanSF
open LeanSF.SymmetricFunction
open LeanSF.CoefficientField

/-! ## Anonymous consumer regressions

The following applications retain coefficient and ambient-type boundaries.
They introduce no named declarations or global enumeration instances.
-/

-- 1. Stable Jacobi--Trudi and the actual finite Schur polynomial agree.
example (R : Type*) [CommRing R] (N n : ℕ) (μ : Nat.Partition n) :
    (specialize R N (schur R μ)).val = finiteSchur R N μ :=
  specialize_schur R N μ

-- 2. The proof-carrying Schur basis has the same finite specialization.
example (R : Type*) [CommRing R] (N n : ℕ) (μ : Nat.Partition n) :
    homogeneousPolynomialSpecialize R N n (schurBasis R n μ) =
      finiteSchur R N μ :=
  homogeneousPolynomialSpecialize_schurBasis R N n μ

-- 3. A single row specializes to finite h_n, including n = 0 and N = 0.
example (R : Type*) [CommRing R] (N n : ℕ) :
    (specialize R N (schur R (Nat.Partition.indiscrete n))).val =
      MvPolynomial.hsymm (Fin N) R n := by
  rw [schur_indiscrete, specialize_complete]

-- 4. Complete products and monomial functions are Hall-dual over a Q-algebra.
example (R : Type*) [CommRing R] [Algebra ℚ R]
    (n : ℕ) (ν μ : Nat.Partition n) :
    hallForm R (completeProduct R ν) (monomialSymmetric R μ) =
      if ν = μ then 1 else 0 :=
  hallForm_completeProduct_monomialSymmetric R ν μ

-- 5. A Hall multiplication adjoint can be used without changing coordinates.
example (R : Type*) [CommRing R] [Algebra ℚ R]
    (f h g : SymmetricFunction R) :
    hallForm R (f * h) g = hallForm R h (perp R f g) :=
  perp_adjoint R f h g

-- 6. The q-scaled monic eigenvector has its actual Schur dominance support.
example (n : ℕ) (μ ν : Nat.Partition n)
    (hν : (schurBasis RationalFunction n).repr
      (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 0) n
        (D0MonicEigenbasis n μ)) ν ≠ 0) : partitionDominanceLE μ ν :=
  D0MonicEigenbasis_q_schur_support n μ ν hν

-- 7. Its leading Schur coordinate is normalized to one.
example (n : ℕ) (μ : Nat.Partition n) :
    (schurBasis RationalFunction n).repr
      (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 0) n
        (D0MonicEigenbasis n μ)) μ = 1 :=
  D0MonicEigenbasis_q_schur_leading n μ

-- 8. Injectivity at the polynomial origin detects rational matrix injectivity.
example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ParameterPolynomial)
    (hzero : Function.Injective ((A.map (MvPolynomial.eval (fun _ => (0 : ℚ)))).mulVec)) :
    Function.Injective ((A.map (algebraMap ParameterPolynomial RationalFunction)).mulVec) :=
  LeanSF.ParameterMatrixSpecialization.mulVec_injective_of_origin_injective A hzero

-- 9. Extract a normalized coordinate from a single sufficiently large alphabet.
example {n N : ℕ} (hn : n ≤ N) (mu : Nat.Partition n)
    (a : Nat.Partition n → RationalFunction)
    (h : (specialize RationalFunction N (modifiedMacdonald mu)).val =
      ∑ lam, a lam • finiteSchur RationalFunction N lam) (lam : Nat.Partition n) :
    modifiedKostka lam mu = a lam :=
  (specialize_modifiedMacdonald_eq_schur_sum_iff hn mu a).mp h lam

-- 10. Duality of first and last positions, including in positive characteristic.
example {K A : Type*} [Field K] [Fintype A] [LinearOrder A] (V : Submodule K (A → K)) :
    FunctionSpace.lastPositions (FunctionSpace.orthogonal V) =
      (FunctionSpace.firstPositions V)ᶜ :=
  FunctionSpace.lastPositions_orthogonal V

-- 11. A covering criterion for perfect duality between complementary degree cutoffs.
example {K A : Type*} [Field K] [Fintype A] [LinearOrder A] (V W : Submodule K (A → K))
    (h : W ≤ FunctionSpace.orthogonal V)
    (hc : ∀ a, a ∈ FunctionSpace.firstPositions V ∨ a ∈ FunctionSpace.lastPositions W) :
    FunctionSpace.orthogonal V = W :=
  FunctionSpace.orthogonal_eq_of_positions h hc

-- 12. A representation of a finite type A Hecke algebra from operator relations.
example {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {n : ℕ} {t : R} {U : Fin (n - 1) → A} (h : TypeAHecke.Relations n t U) :
    ∃! ρ : TypeAHecke.Hecke n t →ₐ[R] A, ∀ i, ρ (TypeAHecke.generator n t i) = U i := by
  refine ⟨TypeAHecke.lift h, TypeAHecke.lift_generator h, fun ρ hρ => ?_⟩
  exact TypeAHecke.hom_ext fun i => (hρ i).trans (TypeAHecke.lift_generator h i).symm

-- 13. The coefficient of an allowed horizontal extension, including the empty strip.
example (R : Type*) [CommRing R] [Algebra ℚ R] {m n r : ℕ}
    (μ : Nat.Partition m) (ν : Nat.Partition n) (hd : m + r = n) (hs : HorizontalStrip μ ν) :
    hallForm R (schur R ν) (schur R μ * complete R r) = 1 := by
  rw [hallForm_schur_mul_complete R μ ν hd, ite_eq_left hs]

-- 14. A filling word and its vector of multiplicities give the same monomial.
example (R : Type*) [CommRing R] {n k : ℕ} (w : Fin n → Fin k) :
    (∏ i, MvPolynomial.X (w i) : MvPolynomial (Fin k) R) =
      MvPolynomial.monomial
        (alphabetExponent fun j => (Finset.univ.filter fun i => w i = j).card) 1 := by
  rw [FundamentalPolynomials.prod_X_eq_monomial]
  have he : FundamentalPolynomials.wordExponent w =
      alphabetExponent (fun j => (Finset.univ.filter fun i => w i = j).card) :=
    Finsupp.ext (FundamentalPolynomials.wordExponent_apply w)
  rw [he]

-- 15. A standardization fiber gives a weighted fundamental sum on any signed alphabet.
example {α R : Type*} [LinearOrder α] [Fintype α] [CommSemiring R] {n : ℕ}
    (w : SignedAlphabet.Letter α → R) (σ : Equiv.Perm (Fin n)) :
    FundamentalShuffle.weightedFiber w σ =
      FundamentalShuffle.weightedFundamental w n (FundamentalWords.ascents (Equiv.refl _) σ) :=
  FundamentalShuffle.weightedFiber_eq_fundamental w σ
