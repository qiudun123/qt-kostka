module

public import SymmetricFunctions.DyckPolynomialLowering
public import SymmetricFunctions.PowerSeriesPartialFractions
public import SymmetricFunctions.FiniteVirtualAlphabet
public import SymmetricFunctions.CoefficientContractNaturality
public import Mathlib.Data.Fin.Tuple.Basic

/-! The actual finite coefficient contraction in e16.5; rankAction j acts on j+1 marks. -/

@[expose] public section

namespace LeanSF.FiniteKernel

theorem map_geometricUnit {R B : Type*} [CommRing R] [CommRing B] (φ : R →+* B) (a : R) :
    PowerSeries.map φ (geometricUnit a : PowerSeries R) =
      (geometricUnit (φ a) : PowerSeries B) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, coeff_geometricUnit, map_pow]

end LeanSF.FiniteKernel

namespace LeanSF.CoefficientField.DyckPolynomial

open SymmetricFunction FiniteKernel

noncomputable def rankCoefficientTranslation (j : ℕ) :
    Symmetric →ₐ[RationalFunction] Polynomial (Level (j + 1)) :=
  (Polynomial.mapAlgHom (addMarked j)).comp (addOneMinusParameterAlphabet 0)

noncomputable def rankVariable (j : ℕ) : Fin (j + 1) → Polynomial (Level (j + 1)) :=
  Fin.lastCases Polynomial.X (fun i : Fin j => Polynomial.C (MvPolynomial.X i.succ))

noncomputable def rankTranslation (j : ℕ) :
    Level (j + 1) →ₐ[RationalFunction] Polynomial (Level (j + 1)) := by
  refine { MvPolynomial.eval₂Hom (rankCoefficientTranslation j).toRingHom (rankVariable j)
    with commutes' := ?_ }
  intro r
  change MvPolynomial.eval₂ (rankCoefficientTranslation j).toRingHom (rankVariable j)
    (MvPolynomial.C (MvPolynomial.C r)) = _
  rw [MvPolynomial.eval₂_C]
  exact (rankCoefficientTranslation j).commutes r

noncomputable def rankKernel (j : ℕ) : PowerSeries (Level (j + 1)) :=
  PowerSeries.map (MvPolynomial.C : Symmetric →+* Level (j + 1))
      (vertexExteriorSeries RationalFunction) *
    (geometricUnit (algebraMap RationalFunction (Level (j + 1)) t * MvPolynomial.X 0) :
      PowerSeries (Level (j + 1)))

noncomputable def rankAction (j : ℕ) :
    Level (j + 1) →ₗ[RationalFunction] Level (j + 1) :=
  (polynomialCoefficientContract RationalFunction (Level (j + 1))
    (fun r => PowerSeries.coeff r (rankKernel j))).comp (rankTranslation j).toLinearMap

theorem rankAction_laurent (j : ℕ) (F : Level (j + 1)) :
    rankAction j F =
      (polynomialAtInverse (rankTranslation j F) *
        (rankKernel j : LaurentSeries (Level (j + 1)))).coeff 0 := by
  rw [coeff_polynomialAtInverse_mul]
  simp only [zero_add, LaurentSeries.coeff_coe_powerSeries]
  rfl

@[simp] theorem rankAction_one (j : ℕ) : rankAction j 1 = 1 := by
  change polynomialCoefficientContract RationalFunction (Level (j + 1))
    (fun r => PowerSeries.coeff r (rankKernel j)) (rankTranslation j 1) = _
  rw [map_one, polynomialCoefficientContract_one]
  rw [rankKernel, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    vertexExteriorSeries, PowerSeries.coeff_mk, pow_zero,
    elementary_zero, one_smul, map_one, one_mul]
  with_unfolding_all
    simpa only [pow_zero] using coeff_geometricUnit
      (algebraMap RationalFunction (Level (j + 1)) t * MvPolynomial.X 0) 0

variable {A ι : Type*} [Field A] [Algebra RationalFunction A] [Algebra ℚ A]

theorem map_evaluate_rankKernel (j : ℕ) (s : Finset ι) (u : ι → A) (y : Fin (j + 1) → A) :
    PowerSeries.map (evaluate (j + 1) s u y).toRingHom (rankKernel j) =
      geometricRatio s u (algebraMap RationalFunction A q) *
        (geometricUnit (algebraMap RationalFunction A t * y 0) : PowerSeries A) := by
  have hc : (evaluate (j + 1) s u y).toRingHom.comp (MvPolynomial.C : Symmetric →+* Level (j + 1)) =
      (virtualAlphabetEvaluation RationalFunction A q s u).toRingHom := by
    apply RingHom.ext
    intro f
    change MvPolynomial.eval₂ (virtualAlphabetEvaluation RationalFunction A q s u).toRingHom y
      (MvPolynomial.C f) = _
    exact MvPolynomial.eval₂_C _ _ f
  have hg : PowerSeries.map (evaluate (j + 1) s u y).toRingHom
      (geometricUnit (algebraMap RationalFunction (Level (j + 1)) t * MvPolynomial.X 0) :
        PowerSeries (Level (j + 1))) =
      (geometricUnit (algebraMap RationalFunction A t * y 0) : PowerSeries A) := by
    have he : (evaluate (j + 1) s u y).toRingHom
        (algebraMap RationalFunction (Level (j + 1)) t * MvPolynomial.X 0) =
        algebraMap RationalFunction A t * y 0 := by
      rw [map_mul]
      exact congrArg₂ (fun a b : A => a * b) ((evaluate (j + 1) s u y).commutes t)
        (MvPolynomial.eval₂_X (virtualAlphabetEvaluation RationalFunction A q s u).toRingHom y
          (0 : Fin (j + 1)))
    have h := map_geometricUnit (evaluate (j + 1) s u y).toRingHom
      (algebraMap RationalFunction (Level (j + 1)) t * MvPolynomial.X 0)
    rw [he] at h
    with_unfolding_all exact h
  have hm : PowerSeries.map (evaluate (j + 1) s u y).toRingHom
      (PowerSeries.map (MvPolynomial.C : Symmetric →+* Level (j + 1))
        (vertexExteriorSeries RationalFunction)) =
      PowerSeries.map (virtualAlphabetEvaluation RationalFunction A q s u).toRingHom
        (vertexExteriorSeries RationalFunction) := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_map]
    exact DFunLike.congr_fun hc (PowerSeries.coeff n (vertexExteriorSeries RationalFunction))
  rw [rankKernel, map_mul, hm, map_virtualAlphabetEvaluation_vertexExteriorSeries, hg]

theorem evaluate_rankAction_contract (j : ℕ) (s : Finset ι) (u : ι → A)
    (y : Fin (j + 1) → A) (F : Level (j + 1)) :
    evaluate (j + 1) s u y (rankAction j F) =
      polynomialCoefficientContract RationalFunction A
        (fun r => PowerSeries.coeff r
          (geometricRatio s u (algebraMap RationalFunction A q) *
            (geometricUnit (algebraMap RationalFunction A t * y 0) : PowerSeries A)))
        ((rankTranslation j F).map (evaluate (j + 1) s u y).toRingHom) := by
  change evaluate (j + 1) s u y
    (polynomialCoefficientContract RationalFunction (Level (j + 1))
      (fun r => PowerSeries.coeff r (rankKernel j)) (rankTranslation j F)) = _
  rw [polynomialCoefficientContract_map]
  congr 2
  funext r
  have h := congrArg (PowerSeries.coeff r) (map_evaluate_rankKernel j s u y)
  simpa only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h

end LeanSF.CoefficientField.DyckPolynomial
