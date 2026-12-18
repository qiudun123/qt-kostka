module

public import SymmetricFunctions.VertexLaurent
public import SymmetricFunctions.CoefficientContractNaturality
public import SymmetricFunctions.OuterLaurentGeometric

/-! Actual conjugation of vertex modes by algebra equivalences, with full Laurent and outer-series semantics. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

variable (R : Type*) [CommRing R]

theorem mappedVertexExterior_coeff (E : SymmetricFunction R ≃ₐ[R] SymmetricFunction R) (k : ℤ) :
    ((PowerSeries.map E.toAlgHom.toRingHom (vertexExteriorSeries R) : LaurentSeries (SymmetricFunction R))).coeff k =
      E (signedElementaryInt R k) := by
  by_cases hk : 0 ≤ k
  · have hc : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
    conv_lhs => rw [← hc]
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_map]
    simp only [vertexExteriorSeries, PowerSeries.coeff_mk]
    change E ((-1 : R) ^ k.toNat • elementary R k.toNat) = _
    rw [signedElementaryInt, ite_eq_left hk]
  · rw [PowerSeries.coeff_coe, ite_eq_left (not_le.mp hk), signedElementaryInt_of_neg R (not_le.mp hk), map_zero]

variable [Algebra ℚ R]

noncomputable def conjugatedAlphabet (a : ℕ+ → Rˣ) (E : SymmetricFunction R ≃ₐ[R] SymmetricFunction R) :
    SymmetricFunction R →ₐ[R] Polynomial (SymmetricFunction R) :=
  (Polynomial.mapAlgHom E.toAlgHom).comp ((addScaledAlphabet R a).comp E.symm.toAlgHom)

noncomputable def conjugatedVertexOperator (a : ℕ+ → Rˣ) (E : SymmetricFunction R ≃ₐ[R] SymmetricFunction R)
    (k : ℤ) : SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  E.toLinearMap.comp ((vertexOperator R a k).comp E.symm.toLinearMap)

theorem conjugatedVertexOperator_contract (a : ℕ+ → Rˣ) (E : SymmetricFunction R ≃ₐ[R] SymmetricFunction R)
    (k : ℤ) (f : SymmetricFunction R) :
    conjugatedVertexOperator R a E k f = polynomialCoefficientContract R (SymmetricFunction R)
      (fun r => E (signedElementaryInt R (k + r))) (conjugatedAlphabet R a E f) := by
  change E.toAlgHom (polynomialCoefficientContract R (SymmetricFunction R)
    (fun r => signedElementaryInt R (k + r)) (addScaledAlphabet R a (E.symm f))) =
      polynomialCoefficientContract R (SymmetricFunction R)
        (fun r => E (signedElementaryInt R (k + r)))
        (Polynomial.mapAlgHom E.toAlgHom (addScaledAlphabet R a (E.symm f)))
  rw [polynomialCoefficientContract_map]
  simp only [AlgEquiv.coe_toAlgHom]

theorem conjugatedVertexOperator_laurent (a : ℕ+ → Rˣ) (E : SymmetricFunction R ≃ₐ[R] SymmetricFunction R)
    (k : ℤ) (f : SymmetricFunction R) :
    conjugatedVertexOperator R a E k f =
      (polynomialAtInverse (conjugatedAlphabet R a E f) *
        ((PowerSeries.map E.toAlgHom.toRingHom (vertexExteriorSeries R)) : LaurentSeries (SymmetricFunction R))).coeff k := by
  rw [coeff_polynomialAtInverse_mul]
  simp only [mappedVertexExterior_coeff]
  exact conjugatedVertexOperator_contract R a E k f

end LeanSF.SymmetricFunction
