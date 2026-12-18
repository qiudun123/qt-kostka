module

public import SymmetricFunctions.CoefficientField
public import Mathlib.Algebra.MvPolynomial.Expand

/-! Concrete Adams maps r(q,t) ↦ r(q^n,t^n), extended to the actual fraction field. -/

@[expose] public section

namespace LeanSF.CoefficientField

noncomputable def polynomialAdams (n : ℕ+) : ParameterPolynomial →ₐ[ℚ] RationalFunction :=
  (IsScalarTower.toAlgHom ℚ ParameterPolynomial RationalFunction).comp (MvPolynomial.expand (n : ℕ))

theorem polynomialAdams_injective (n : ℕ+) : Function.Injective (polynomialAdams n) :=
  polynomialEmbedding_injective.comp (MvPolynomial.expand_injective n.property)

noncomputable def adams (n : ℕ+) : RationalFunction →ₐ[ℚ] RationalFunction :=
  IsFractionRing.liftAlgHom (R := ℚ) (K := RationalFunction) (polynomialAdams_injective n)

@[simp] theorem adams_polynomial (n : ℕ+) (f : ParameterPolynomial) :
    adams n (algebraMap ParameterPolynomial RationalFunction f) =
      algebraMap ParameterPolynomial RationalFunction (MvPolynomial.expand (n : ℕ) f) := by
  simp only [adams, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap,
    polynomialAdams]
  rfl

@[simp] theorem adams_parameter (n : ℕ+) (i : Fin 2) : adams n (parameter i) = parameter i ^ (n : ℕ) := by
  simp only [parameter, adams_polynomial, MvPolynomial.expand_X, map_pow]

@[simp] theorem adams_q (n : ℕ+) : adams n q = q ^ (n : ℕ) := adams_parameter n 0
@[simp] theorem adams_t (n : ℕ+) : adams n t = t ^ (n : ℕ) := adams_parameter n 1

theorem adams_injective (n : ℕ+) : Function.Injective (adams n) := (adams n).injective

theorem parameter_algHom_ext {f g : RationalFunction →ₐ[ℚ] RationalFunction}
    (h : ∀ i : Fin 2, f (parameter i) = g (parameter i)) : f = g := by
  have hp : f.comp (IsScalarTower.toAlgHom ℚ ParameterPolynomial RationalFunction) =
      g.comp (IsScalarTower.toAlgHom ℚ ParameterPolynomial RationalFunction) := by
    ext i : 1
    exact h i
  apply AlgHom.toRingHom_injective
  apply IsFractionRing.ringHom_ext (A := ParameterPolynomial)
  intro p
  exact DFunLike.congr_fun hp p

theorem adams_one : adams 1 = AlgHom.id ℚ RationalFunction := by
  apply parameter_algHom_ext
  intro i
  simp only [adams_parameter, PNat.val_ofNat, pow_one, AlgHom.id_apply]

theorem adams_mul (m n : ℕ+) : adams (m * n) = (adams m).comp (adams n) := by
  apply parameter_algHom_ext
  intro i
  change adams (m * n) (parameter i) = adams m (adams n (parameter i))
  rw [adams_parameter, adams_parameter, map_pow, adams_parameter]
  change parameter i ^ ((m : ℕ) * (n : ℕ)) = (parameter i ^ (m : ℕ)) ^ (n : ℕ)
  exact pow_mul _ _ _

@[simp] theorem adams_M (n : ℕ+) : adams n M = plethysticDenominator n := by
  simp only [M, plethysticDenominator, map_mul, map_sub, map_one, adams_q, adams_t]

theorem adams_plethysticDenominator (m n : ℕ+) :
    adams m (plethysticDenominator n) = plethysticDenominator (m * n) := by
  rw [← adams_M n, ← AlgHom.comp_apply, ← adams_mul, adams_M]

end LeanSF.CoefficientField
