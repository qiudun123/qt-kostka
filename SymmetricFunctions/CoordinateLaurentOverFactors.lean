module

public import SymmetricFunctions.CoordinateAlphabetBaseChange
public import SymmetricFunctions.ParameterCoordinateSeries
public import SymmetricFunctions.PowerSeriesFiniteKernel
public import SymmetricFunctions.ConjugatedVertexOperator
public import SymmetricFunctions.InversePolynomialHom
public import SymmetricFunctions.InverseSeriesFactor

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## CoordinateSeriesBaseChange -/

section

/-! Actual coordinate exterior and M-addition generating factors over an extended coefficient algebra. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction PowerSeriesFactor

variable (S : Type*) [CommRing S] [Algebra RationalFunction S]

theorem coefficientBaseChange_elementarySeries :
    PowerSeries.map (coefficientBaseChange RationalFunction S).toRingHom
      (elementarySeries RationalFunction) = elementarySeries S := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, elementarySeries, PowerSeries.coeff_mk]
  exact coefficientBaseChange_elementary RationalFunction S n

variable [Algebra ℚ S]

theorem coefficientBaseChange_coordinateExterior (i : Fin 2) :
    PowerSeries.map (coefficientBaseChange RationalFunction S).toRingHom
      (PowerSeries.map (parameterCompleteCoordinates i).toAlgHom.toRingHom (vertexExteriorSeries RationalFunction)) =
        PowerSeries.map (parameterCoordinatesOver S i).toAlgHom.toRingHom (vertexExteriorSeries S) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, vertexExteriorSeries, PowerSeries.coeff_mk]
  change coefficientBaseChange RationalFunction S (parameterCompleteCoordinates i
    ((-1 : RationalFunction) ^ n • elementary RationalFunction n)) =
      parameterCoordinatesOver S i ((-1 : S) ^ n • elementary S n)
  rw [coefficientBaseChange_parameterCoordinates, coefficientBaseChange_smul,
    coefficientBaseChange_elementary]
  simp only [map_pow, map_neg, map_one]

theorem coordinateExteriorOver_mul_elementary (i : Fin 2) :
    PowerSeries.map (parameterCoordinatesOver S i).toAlgHom.toRingHom (vertexExteriorSeries S) *
        elementarySeries S =
      PowerSeries.rescale (MvPolynomial.C (algebraMap RationalFunction S (parameter i))) (elementarySeries S) := by
  have hR : PowerSeries.map (coefficientBaseChange RationalFunction S).toRingHom
      (PowerSeries.rescale (MvPolynomial.C (parameter i)) (elementarySeries RationalFunction)) =
        PowerSeries.rescale (MvPolynomial.C (algebraMap RationalFunction S (parameter i))) (elementarySeries S) := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_rescale, elementarySeries, PowerSeries.coeff_mk]
    change coefficientBaseChange RationalFunction S
      (MvPolynomial.C (parameter i) ^ n * elementary RationalFunction n) = _
    rw [map_mul, map_pow, coefficientBaseChange_C, coefficientBaseChange_elementary]
  have h := congrArg (PowerSeries.map (coefficientBaseChange RationalFunction S).toRingHom)
    (map_parameterCompleteCoordinates_vertexExterior_mul_elementary i)
  rw [map_mul, coefficientBaseChange_coordinateExterior, coefficientBaseChange_elementarySeries, hR] at h
  exact h

theorem parameterCoordinateAddMOver_elementarySeries_factor (i : Fin 2) :
    (1 - PowerSeries.C (Polynomial.X : Polynomial (SymmetricFunction S)) * PowerSeries.X) *
        PowerSeries.map (parameterCoordinateAddMOver S i).toRingHom (elementarySeries S) =
      (1 - PowerSeries.C (algebraMap RationalFunction S (parameter i.rev) •
        (Polynomial.X : Polynomial (SymmetricFunction S))) * PowerSeries.X) *
        PowerSeries.map (Polynomial.C : SymmetricFunction S →+* Polynomial (SymmetricFunction S)) (elementarySeries S) := by
  let φ := Polynomial.mapAlgHom (coefficientBaseChange RationalFunction S)
  have hX : φ.toRingHom Polynomial.X = (Polynomial.X : Polynomial (SymmetricFunction S)) := by
    exact Polynomial.map_X _
  have hb : φ.toRingHom (parameter i.rev • (Polynomial.X : Polynomial Symmetric)) =
      algebraMap RationalFunction S (parameter i.rev) • (Polynomial.X : Polynomial (SymmetricFunction S)) := by
    change Polynomial.mapAlgHom (coefficientBaseChange RationalFunction S) (parameter i.rev • Polynomial.X) = _
    rw [polynomialBaseChange_smul,
      (show Polynomial.mapAlgHom (coefficientBaseChange RationalFunction S) Polynomial.X = Polynomial.X from hX)]
  have hF : PowerSeries.map φ.toRingHom
      (PowerSeries.map (parameterCoordinateAddM i).toRingHom (elementarySeries RationalFunction)) =
        PowerSeries.map (parameterCoordinateAddMOver S i).toRingHom (elementarySeries S) := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_map, elementarySeries, PowerSeries.coeff_mk]
    change Polynomial.mapAlgHom (coefficientBaseChange RationalFunction S)
      (parameterCoordinateAddM i (elementary RationalFunction n)) = _
    rw [coefficientBaseChange_parameterCoordinateAddM, coefficientBaseChange_elementary]
    rfl
  have hG : PowerSeries.map φ.toRingHom
      (PowerSeries.map (Polynomial.C : Symmetric →+* Polynomial Symmetric) (elementarySeries RationalFunction)) =
        PowerSeries.map (Polynomial.C : SymmetricFunction S →+* Polynomial (SymmetricFunction S)) (elementarySeries S) := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_map, elementarySeries, PowerSeries.coeff_mk]
    change Polynomial.mapAlgHom (coefficientBaseChange RationalFunction S)
      (Polynomial.C (elementary RationalFunction n)) = _
    rw [Polynomial.coe_mapAlgHom, Polynomial.map_C]
    change Polynomial.C (coefficientBaseChange RationalFunction S (elementary RationalFunction n)) = _
    rw [coefficientBaseChange_elementary]
  have h := map_rescale_linear_factor (A := Polynomial Symmetric) (B := Polynomial (SymmetricFunction S))
    φ.toRingHom 1
    (PowerSeries.map (parameterCoordinateAddM i).toRingHom (elementarySeries RationalFunction))
    (PowerSeries.map (Polynomial.C : Symmetric →+* Polynomial Symmetric) (elementarySeries RationalFunction))
    Polynomial.X (parameter i.rev • Polynomial.X) (parameterCoordinateAddM_elementarySeries_factor i)
  simp only [one_mul, PowerSeries.rescale_one, RingHom.id_apply] at h
  rw [hX, hb, hF, hG] at h
  exact h

end LeanSF.CoefficientField

end

/-! ## CoordinateLaurentBaseChange -/

section

/-! Actual conjugated Macdonald Laurent semantics over every extended coefficient algebra. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

variable (S : Type*) [CommRing S] [Algebra ℚ S] [Algebra RationalFunction S]

noncomputable def parameterCoordinateLaurentOver (i : Fin 2) :
    SymmetricFunction S →ₐ[S] LaurentSeries (SymmetricFunction S) :=
  (polynomialAtInverseAlgHomOver S (SymmetricFunction S)).comp (parameterCoordinateAddMOver S i)

@[simp] theorem parameterCoordinateLaurentOver_apply (i : Fin 2) (f : SymmetricFunction S) :
    parameterCoordinateLaurentOver S i f = polynomialAtInverse (parameterCoordinateAddMOver S i f) :=
  polynomialAtInverseAlgHomOver_apply S (SymmetricFunction S) (parameterCoordinateAddMOver S i f)

@[simp] theorem parameterCoordinateLaurentOver_C (i : Fin 2) (s : S) :
    parameterCoordinateLaurentOver S i (MvPolynomial.C s) = HahnSeries.C (MvPolynomial.C s) := by
  change parameterCoordinateLaurentOver S i (algebraMap S (SymmetricFunction S) s) = _
  rw [AlgHom.commutes, algebraMap_laurent]
  rfl

theorem parameterCoordinateDOver_laurent (i : Fin 2) (k : ℤ) (f : SymmetricFunction S) :
    parameterCoordinateDOver S i k f =
      (parameterCoordinateLaurentOver S i f *
        ((PowerSeries.map (parameterCoordinatesOver S i).toAlgHom.toRingHom
          (vertexExteriorSeries S)) : LaurentSeries (SymmetricFunction S))).coeff k := by
  rw [parameterCoordinateLaurentOver_apply]
  exact conjugatedVertexOperator_laurent S (coefficientWeights RationalFunction S denominatorUnit)
    (parameterCoordinatesOver S i) k f

end LeanSF.CoefficientField

end

/-! ## CoordinateLaurentOverFactors -/

section

/-! The actual inverse-Laurent coordinate alphabet has its required generating factor over the coefficient extension. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction PowerSeriesFactor

variable (S : Type*) [CommRing S] [Algebra ℚ S] [Algebra RationalFunction S]

theorem parameterCoordinateLaurentOver_elementarySeries_factor (i : Fin 2) :
    (1 - PowerSeries.C (HahnSeries.single (-1 : ℤ) (1 : SymmetricFunction S)) * PowerSeries.X) *
        PowerSeries.map (parameterCoordinateLaurentOver S i).toRingHom (elementarySeries S) =
      (1 - PowerSeries.C (HahnSeries.single (-1 : ℤ)
        (MvPolynomial.C (algebraMap RationalFunction S (parameter i.rev)))) * PowerSeries.X) *
        PowerSeries.map (HahnSeries.C : SymmetricFunction S →+* LaurentSeries (SymmetricFunction S)) (elementarySeries S) := by
  let φ := polynomialAtInverseAlgHomOver S (SymmetricFunction S)
  have hF : PowerSeries.map φ.toRingHom
      (PowerSeries.map (parameterCoordinateAddMOver S i).toRingHom (elementarySeries S)) =
        PowerSeries.map (parameterCoordinateLaurentOver S i).toRingHom (elementarySeries S) := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
    rfl
  have hG : PowerSeries.map φ.toRingHom
      (PowerSeries.map (Polynomial.C : SymmetricFunction S →+* Polynomial (SymmetricFunction S)) (elementarySeries S)) =
        PowerSeries.map (HahnSeries.C : SymmetricFunction S →+* LaurentSeries (SymmetricFunction S)) (elementarySeries S) := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
    change polynomialAtInverseAlgHomOver S (SymmetricFunction S) (Polynomial.C _) = _
    rw [polynomialAtInverseAlgHomOver_apply, polynomialAtInverse_C]
  have h := inverse_variable_factor S (SymmetricFunction S)
    (PowerSeries.map (parameterCoordinateAddMOver S i).toRingHom (elementarySeries S))
    (PowerSeries.map (Polynomial.C : SymmetricFunction S →+* Polynomial (SymmetricFunction S)) (elementarySeries S))
    (algebraMap RationalFunction S (parameter i.rev)) (parameterCoordinateAddMOver_elementarySeries_factor S i)
  rw [hF, hG] at h
  exact h

end LeanSF.CoefficientField

end

