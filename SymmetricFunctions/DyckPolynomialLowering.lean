module

public import SymmetricFunctions.ParameterVertex
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.MvPolynomial.Equiv
import all Mathlib.RingTheory.OreLocalization.Basic

/-! The concrete lowering action is finite coefficient contraction in the last marked variable. -/

@[expose] public section

namespace LeanSF.CoefficientField.DyckPolynomial

open SymmetricFunction

abbrev Level (j : ℕ) := MvPolynomial (Fin j) Symmetric

noncomputable def initialExponent {j : ℕ} (d : Fin (j + 1) →₀ ℕ) : Fin j →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => d i.castSucc)

@[simp] theorem initialExponent_apply {j : ℕ} (d : Fin (j + 1) →₀ ℕ) (i : Fin j) :
    initialExponent d i = d i.castSucc := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun i : Fin j => d i.castSucc)) i

noncomputable def lower (j : ℕ) : Level (j + 1) →ₗ[RationalFunction] Level j := by
  with_unfolding_all
    exact (Finsupp.lsum RationalFunction (fun d =>
      ((MvPolynomial.monomial (initialExponent d)).restrictScalars RationalFunction).comp
        (parameterD 0 (d (Fin.last j) : ℤ)))).comp
      (AddMonoidAlgebra.coeffLinearEquiv RationalFunction).toLinearMap

theorem lower_monomial {j : ℕ} (d : Fin (j + 1) →₀ ℕ) (f : Symmetric) :
    lower j (MvPolynomial.monomial d f) =
      MvPolynomial.monomial (initialExponent d) (parameterD 0 (d (Fin.last j) : ℤ) f) := by
  with_unfolding_all
    let G : (Fin (j + 1) →₀ ℕ) → (Symmetric →ₗ[RationalFunction] Level j) := fun e =>
      ((MvPolynomial.monomial (initialExponent e)).restrictScalars RationalFunction).comp
        (parameterD 0 (e (Fin.last j) : ℤ))
    change (Finsupp.lsum RationalFunction G) (Finsupp.single d f) = _
    rw [Finsupp.lsum_single]
    rfl

theorem lower_monomial_laurent {j : ℕ} (d : Fin (j + 1) →₀ ℕ) (f : Symmetric) :
    lower j (MvPolynomial.monomial d f) = MvPolynomial.monomial (initialExponent d)
      ((polynomialAtInverse (addOneMinusParameterAlphabet 0 f) *
        (vertexExteriorSeries RationalFunction : LaurentSeries Symmetric)).coeff
          (d (Fin.last j) : ℤ)) := by
  rw [lower_monomial, parameterD_laurent]

@[simp] theorem initialExponent_zero (j : ℕ) :
    initialExponent (0 : Fin (j + 1) →₀ ℕ) = 0 := by
  ext i
  simp only [initialExponent_apply, Finsupp.zero_apply]

@[simp] theorem lower_C (j : ℕ) (f : Symmetric) :
    lower j (MvPolynomial.C f) = MvPolynomial.C (parameterD 0 0 f) := by
  change lower j (MvPolynomial.monomial 0 f) = _
  rw [lower_monomial, initialExponent_zero]
  rfl

@[simp] theorem lower_X_last (j : ℕ) :
    lower j (MvPolynomial.X (Fin.last j)) =
      MvPolynomial.C (-elementary RationalFunction 1) := by
  classical
  change lower j (MvPolynomial.monomial (Finsupp.single (Fin.last j) 1) 1) = _
  have hi : initialExponent (Finsupp.single (Fin.last j) 1) = 0 := by
    ext i
    simp only [initialExponent_apply, Finsupp.single_apply,
      ite_eq_right (ne_of_gt (Fin.castSucc_lt_last i)), Finsupp.zero_apply]
  rw [lower_monomial, hi]
  simp only [Finsupp.single_eq_same]
  rw [MvPolynomial.C_apply]
  have h := congrArg (MvPolynomial.monomial (0 : Fin j →₀ ℕ)) (parameterD_one_nat 0 1)
  simpa only [Nat.cast_one, pow_one, neg_smul, one_smul] using h

noncomputable def addMarked (j : ℕ) : Symmetric →ₐ[RationalFunction] Level (j + 1) :=
  ((Polynomial.aeval
    (algebraMap RationalFunction (Level (j + 1)) t * MvPolynomial.X 0)).restrictScalars
      RationalFunction).comp (addScaledAlphabet RationalFunction qMinusOneUnit)

theorem addMarked_powerSum (j : ℕ) (k : ℕ+) :
    addMarked j (powerSum RationalFunction k) =
      MvPolynomial.C (powerSum RationalFunction k) +
        ((q ^ (k : ℕ) - 1) * t ^ (k : ℕ)) •
          (MvPolynomial.X (0 : Fin (j + 1)) ^ (k : ℕ)) := by
  simp only [addMarked, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    addScaledAlphabet_powerSum, map_add, map_smul, map_pow,
    Polynomial.aeval_C, Polynomial.aeval_X]
  simp only [qMinusOneUnit, Units.val_mk0, mul_pow]
  simp only [Algebra.smul_def, map_mul, map_pow, MvPolynomial.algebraMap_eq]
  ring

noncomputable def raiseStar (j : ℕ) : Level j →ₐ[RationalFunction] Level (j + 1) := by
  refine { MvPolynomial.eval₂Hom (addMarked j).toRingHom
    (fun i : Fin j => MvPolynomial.X i.succ) with commutes' := ?_ }
  intro r
  change MvPolynomial.eval₂ (addMarked j).toRingHom
    (fun i : Fin j => MvPolynomial.X i.succ) (MvPolynomial.C (MvPolynomial.C r)) = _
  rw [MvPolynomial.eval₂_C]
  exact (addMarked j).commutes r

@[simp] theorem raiseStar_C (j : ℕ) (f : Symmetric) :
    raiseStar j (MvPolynomial.C f) = addMarked j f := by
  exact MvPolynomial.eval₂_C _ _ f

@[simp] theorem raiseStar_X {j : ℕ} (i : Fin j) :
    raiseStar j (MvPolynomial.X i) = MvPolynomial.X i.succ := by
  exact MvPolynomial.eval₂_X _ _ i

theorem raiseStar_monomial {j : ℕ} (d : Fin j →₀ ℕ) (f : Symmetric) :
    raiseStar j (MvPolynomial.monomial d f) =
      addMarked j f * d.prod (fun i e => MvPolynomial.X i.succ ^ e) := by
  exact MvPolynomial.eval₂_monomial _ _

end LeanSF.CoefficientField.DyckPolynomial
