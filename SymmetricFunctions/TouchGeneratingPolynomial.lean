module

public import SymmetricFunctions.PolynomialWeightedEvaluation
public import SymmetricFunctions.ParameterAlphabet
public import SymmetricFunctions.ZeroAlphabet
public import SymmetricFunctions.DifferenceAlphabet
import all Mathlib.RingTheory.OreLocalization.Basic

/-! The manuscript's actual e_d[X(1-z)/(1-q)] polynomial, not an unspecified homogeneous input. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

@[expose] noncomputable def touchPowerFactor (n : ℕ+) : Polynomial RationalFunction :=
  Polynomial.C (1 - q ^ (n : ℕ))⁻¹ * (1 - Polynomial.X ^ (n : ℕ))

@[expose] noncomputable def touchGeneratingHom :
    Symmetric →ₐ[RationalFunction] Polynomial Symmetric :=
  polynomialPowerScale RationalFunction touchPowerFactor

@[expose] noncomputable def touchGeneratingPolynomial (d : ℕ) : Polynomial Symmetric :=
  touchGeneratingHom (elementary RationalFunction d)

theorem touchPowerFactor_natDegree_le (n : ℕ+) : (touchPowerFactor n).natDegree ≤ (n : ℕ) := by
  with_unfolding_all
    apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_C, zero_add]
    apply (Polynomial.natDegree_sub_le _ _).trans
    rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
    exact max_le (Nat.zero_le _) le_rfl

theorem touchGeneratingPolynomial_natDegree_le (d : ℕ) :
    (touchGeneratingPolynomial d).natDegree ≤ d := by
  with_unfolding_all
    exact polynomialPowerScale_natDegree_le RationalFunction touchPowerFactor
      touchPowerFactor_natDegree_le (elementary_isHomogeneous RationalFunction d)

theorem touchGeneratingPolynomial_coeff_isHomogeneous (d j : ℕ) :
    IsHomogeneous ((touchGeneratingPolynomial d).coeff j) d := by
  with_unfolding_all
    exact polynomialPowerScale_coeff_isHomogeneous RationalFunction touchPowerFactor
      (elementary_isHomogeneous RationalFunction d) j

theorem touchGeneratingHom_eval (z : RationalFunction) (f : Symmetric) :
    (touchGeneratingHom f).eval (MvPolynomial.C z) =
      differenceAlphabet RationalFunction z (inverseOneMinusParameter 0 f) := by
  with_unfolding_all
    rw [touchGeneratingHom, polynomialPowerScale_eval]
    have h : powerScale RationalFunction (fun n => (touchPowerFactor n).eval z) =
        (differenceAlphabet RationalFunction z).comp (inverseOneMinusParameter 0).toAlgHom := by
      apply power_algHom_ext
      intro n
      simp only [powerScale_powerSum, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        inverseOneMinusParameter_powerSum, map_smul, differenceAlphabet_powerSum, smul_smul,
        touchPowerFactor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
      rfl
    exact DFunLike.congr_fun h f

theorem touchGeneratingHom_eval_q (f : Symmetric) :
    (touchGeneratingHom f).eval (MvPolynomial.C q) = f := by
  with_unfolding_all
    rw [touchGeneratingHom_eval]
    have h : differenceAlphabet RationalFunction q = (oneMinusParameter 0).toAlgHom := by
      apply power_algHom_ext
      intro n
      rw [differenceAlphabet_powerSum]
      exact (oneMinusParameter_powerSum 0 n).symm
    rw [h]
    exact (oneMinusParameter 0).apply_symm_apply f

theorem touchGeneratingHom_eval_one (f : Symmetric) :
    (touchGeneratingHom f).eval (1 : Symmetric) = MvPolynomial.C (zeroAlphabet RationalFunction f) := by
  with_unfolding_all
    have h : ((Polynomial.aeval (1 : Symmetric)).restrictScalars RationalFunction).comp
        touchGeneratingHom = (Algebra.ofId RationalFunction Symmetric).comp (zeroAlphabet RationalFunction) := by
      apply power_algHom_ext
      intro n
      change (touchGeneratingHom (powerSum RationalFunction n)).eval 1 =
        MvPolynomial.C (zeroAlphabet RationalFunction (powerSum RationalFunction n))
      rw [touchGeneratingHom, polynomialPowerScale_powerSum,
        zeroAlphabet_of_isHomogeneous_pos RationalFunction
          (powerSum_isHomogeneous RationalFunction n) n.property]
      simp only [Polynomial.eval_mul, Polynomial.eval_map, touchPowerFactor,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_sub, Polynomial.eval₂_one,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, one_pow, sub_self, mul_zero, zero_mul, map_zero]
    exact DFunLike.congr_fun h f

@[simp] theorem touchGeneratingPolynomial_zero : touchGeneratingPolynomial 0 = 1 := by
  rw [touchGeneratingPolynomial, elementary_zero, map_one]

theorem touchGeneratingPolynomial_eval_q (d : ℕ) :
    (touchGeneratingPolynomial d).eval (MvPolynomial.C q) = elementary RationalFunction d :=
  touchGeneratingHom_eval_q _

theorem touchGeneratingPolynomial_eval_one {d : ℕ} (hd : 0 < d) :
    (touchGeneratingPolynomial d).eval (1 : Symmetric) = 0 := by
  rw [touchGeneratingPolynomial, touchGeneratingHom_eval_one,
    zeroAlphabet_of_isHomogeneous_pos RationalFunction (elementary_isHomogeneous RationalFunction d) hd,
    map_zero]

end LeanSF.CoefficientField
