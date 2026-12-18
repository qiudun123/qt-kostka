module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Algebra.Rat

/-!
# The concrete coefficient field Q(q,t)

Both parameters are actual indeterminates in the fraction field of a polynomial
ring over Q. No independence or denominator assumptions are supplied by callers.
The degree-n plethystic denominator for X/M is (1-q^n)(1-t^n), rather than M^n.
-/

@[expose] public section

namespace LeanSF.CoefficientField

abbrev ParameterPolynomial := MvPolynomial (Fin 2) ℚ
abbrev RationalFunction := FractionRing ParameterPolynomial

/-- Pin the localization algebra before adding CharZero, keeping scalar actions
consistent with later imports of the generic division-ring rational algebra. -/
noncomputable instance (priority := 1100) rationalFunctionRatAlgebra : Algebra ℚ RationalFunction := inferInstance

instance rationalFunctionCharZero : CharZero RationalFunction where
  cast_injective := by
    intro m n h
    apply Nat.cast_injective (R := ℚ)
    apply (algebraMap ℚ RationalFunction).injective
    simpa only [map_natCast] using h

noncomputable def parameter (i : Fin 2) : RationalFunction :=
  algebraMap ParameterPolynomial RationalFunction (MvPolynomial.X i)

noncomputable def q : RationalFunction := parameter 0
noncomputable def t : RationalFunction := parameter 1

theorem polynomialEmbedding_injective :
    Function.Injective (algebraMap ParameterPolynomial RationalFunction) :=
  IsFractionRing.injective _ _

theorem parameter_ne_zero (i : Fin 2) : parameter i ≠ 0 := by
  intro h
  have hx : (MvPolynomial.X i : ParameterPolynomial) ≠ 0 := MvPolynomial.X_ne_zero i
  apply hx
  apply polynomialEmbedding_injective
  simpa only [parameter, map_zero] using h

theorem parameter_algebraicIndependent : AlgebraicIndependent ℚ parameter := by
  exact (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
    (f := IsScalarTower.toAlgHom ℚ ParameterPolynomial RationalFunction)
    polynomialEmbedding_injective

theorem parameter_pow_ne_one (i : Fin 2) (k : ℕ) (hk : 0 < k) : parameter i ^ k ≠ 1 := by
  intro h
  have hp : (MvPolynomial.X i : ParameterPolynomial) ^ k = 1 := by
    apply polynomialEmbedding_injective
    simpa only [map_pow, map_one, parameter] using h
  have hd := congrArg MvPolynomial.totalDegree hp
  simp only [MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_one] at hd
  exact hk.ne' hd

theorem one_sub_parameter_pow_ne_zero (i : Fin 2) (k : ℕ) (hk : 0 < k) :
    1 - parameter i ^ k ≠ 0 := by
  intro h
  exact parameter_pow_ne_one i k hk (sub_eq_zero.mp h).symm

theorem q_pow_ne_one (k : ℕ) (hk : 0 < k) : q ^ k ≠ 1 :=
  parameter_pow_ne_one 0 k hk

theorem t_pow_ne_one (k : ℕ) (hk : 0 < k) : t ^ k ≠ 1 :=
  parameter_pow_ne_one 1 k hk

noncomputable def M : RationalFunction := (1 - q) * (1 - t)

noncomputable def plethysticDenominator (k : ℕ+) : RationalFunction :=
  (1 - q ^ (k : ℕ)) * (1 - t ^ (k : ℕ))

theorem plethysticDenominator_ne_zero (k : ℕ+) : plethysticDenominator k ≠ 0 :=
  mul_ne_zero (one_sub_parameter_pow_ne_zero 0 k k.property)
    (one_sub_parameter_pow_ne_zero 1 k k.property)

theorem M_ne_zero : M ≠ 0 := by
  simpa only [M, plethysticDenominator, PNat.val_ofNat, pow_one] using
    plethysticDenominator_ne_zero 1

end LeanSF.CoefficientField
