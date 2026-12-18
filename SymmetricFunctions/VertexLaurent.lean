module

public import SymmetricFunctions.VertexOperator
public import SymmetricFunctions.InversePolynomialSeries
public import SymmetricFunctions.SymmetricSeries
public import SymmetricFunctions.AlphabetSeries

/-! Exact Laurent coefficient semantics for every integer vertex mode. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def vertexExteriorSeries (R : Type*) [CommRing R] : PowerSeries (SymmetricFunction R) :=
  PowerSeries.mk (fun r => (-1 : R) ^ r • elementary R r)

theorem vertexExteriorSeries_eq_rescale (R : Type*) [CommRing R] :
    vertexExteriorSeries R = PowerSeries.rescale (-1) (elementarySeries R) := by
  apply PowerSeries.ext
  intro r
  simp only [vertexExteriorSeries, elementarySeries, PowerSeries.coeff_mk, PowerSeries.coeff_rescale,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one]

theorem vertexExteriorSeries_laurent_coeff (R : Type*) [CommRing R] (k : ℤ) :
    ((vertexExteriorSeries R : LaurentSeries (SymmetricFunction R))).coeff k =
      signedElementaryInt R k := by
  by_cases hk : 0 ≤ k
  · have hc : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
    conv_lhs => rw [← hc]
    rw [LaurentSeries.coeff_coe_powerSeries]
    simp only [vertexExteriorSeries, PowerSeries.coeff_mk, signedElementaryInt, ite_eq_left hk]
  · rw [PowerSeries.coeff_coe, ite_eq_left (not_le.mp hk),
      signedElementaryInt_of_neg R (not_le.mp hk)]

theorem vertexOperator_eq_laurent_coeff (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (k : ℤ) (f : SymmetricFunction R) :
    vertexOperator R a k f =
      (polynomialAtInverse (addScaledAlphabet R a f) *
        (vertexExteriorSeries R : LaurentSeries (SymmetricFunction R))).coeff k := by
  rw [coeff_polynomialAtInverse_mul]
  simp only [vertexExteriorSeries_laurent_coeff]
  rfl

theorem specialize_vertexExteriorSeries (R : Type*) [CommRing R] (N : ℕ) :
    let φ : SymmetricFunction R →ₐ[R] MvPolynomial (Fin N) R :=
      (MvPolynomial.symmetricSubalgebra (Fin N) R).val.comp (specialize R N)
    PowerSeries.map φ.toRingHom (vertexExteriorSeries R) =
      AlphabetSeries.elementary (Finset.univ.val.map (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R)) := by
  intro φ
  apply PowerSeries.ext
  intro r
  simp only [PowerSeries.coeff_map, vertexExteriorSeries, AlphabetSeries.elementary,
    PowerSeries.coeff_mk]
  change φ ((-1 : R) ^ r • elementary R r) = _
  rw [map_smul]
  have he : φ (elementary R r) = MvPolynomial.esymm (Fin N) R r := by
    exact congrArg Subtype.val (specialize_elementary R N r)
  rw [he, Algebra.smul_def, MvPolynomial.esymm_eq_multiset_esymm]
  simp only [MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one]

theorem specialize_vertexExteriorSeries_eq_prod (R : Type*) [CommRing R] (N : ℕ) :
    let φ : SymmetricFunction R →ₐ[R] MvPolynomial (Fin N) R :=
      (MvPolynomial.symmetricSubalgebra (Fin N) R).val.comp (specialize R N)
    PowerSeries.map φ.toRingHom (vertexExteriorSeries R) =
      ∏ i : Fin N, (1 - PowerSeries.C (MvPolynomial.X i) * PowerSeries.X) := by
  classical
  intro φ
  rw [specialize_vertexExteriorSeries, AlphabetSeries.elementary_eq_prod]
  simp only [Multiset.map_map, Finset.prod_eq_multiset_prod, Function.comp_def]

end LeanSF.SymmetricFunction
