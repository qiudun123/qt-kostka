module

public import SymmetricFunctions.AddOneAlphabet
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! Adding z has the actual finite-alphabet meaning of separating the first variable. -/

@[expose] public section

namespace LeanSF

theorem finSuccEquiv_psum (R : Type*) [CommSemiring R] (N k : ℕ) :
    MvPolynomial.finSuccEquiv R N (MvPolynomial.psum (Fin (N + 1)) R k) =
      Polynomial.C (MvPolynomial.psum (Fin N) R k) + Polynomial.X ^ k := by
  rw [MvPolynomial.psum, map_sum, Fin.sum_univ_succ]
  simp only [map_pow, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
  rw [add_comm, MvPolynomial.psum, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_pow]

namespace SymmetricFunction

theorem finSuccEquiv_specialize_addOne (R : Type*) [CommRing R] [Algebra ℚ R]
    (N : ℕ) (f : SymmetricFunction R) :
    MvPolynomial.finSuccEquiv R N (specialize R (N + 1) f).val =
      Polynomial.mapAlgHom ((MvPolynomial.symmetricSubalgebra (Fin N) R).val.comp (specialize R N))
        (addOneAlphabet R f) := by
  let φ := (MvPolynomial.symmetricSubalgebra (Fin N) R).val.comp (specialize R N)
  have heq : (MvPolynomial.finSuccEquiv R N).toAlgHom.comp
      ((MvPolynomial.symmetricSubalgebra (Fin (N + 1)) R).val.comp (specialize R (N + 1))) =
      (Polynomial.mapAlgHom φ).comp (addOneAlphabet R) := by
    apply power_algHom_ext
    intro k
    change MvPolynomial.finSuccEquiv R N (specialize R (N + 1) (powerSum R k)).val =
      Polynomial.mapAlgHom φ (addOneAlphabet R (powerSum R k))
    rw [specialize_powerSum, finSuccEquiv_psum, addOneAlphabet_powerSum]
    simp only [Polynomial.coe_mapAlgHom, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X]
    change Polynomial.C (MvPolynomial.psum (Fin N) R (k : ℕ)) + Polynomial.X ^ (k : ℕ) =
      Polynomial.C (specialize R N (powerSum R k)).val + Polynomial.X ^ (k : ℕ)
    rw [specialize_powerSum]
  exact DFunLike.congr_fun heq f

theorem specialize_addOne_coeff (R : Type*) [CommRing R] [Algebra ℚ R]
    (N : ℕ) (f : SymmetricFunction R) (r : ℕ) (s : Fin N →₀ ℕ) :
    (specialize R N ((addOneAlphabet R f).coeff r)).val.coeff s =
      (specialize R (N + 1) f).val.coeff (s.cons r) := by
  have h := congrArg (fun p : Polynomial (MvPolynomial (Fin N) R) => (p.coeff r).coeff s)
    (finSuccEquiv_specialize_addOne R N f)
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_mapAlgHom_apply] at h
  exact h.symm

theorem hallForm_right_one_eq_specialize_zero (R : Type*) [CommRing R] [Algebra ℚ R]
    (f : SymmetricFunction R) :
    hallForm R f 1 = (specialize R 0 f).val.coeff 0 := by
  rw [hallForm_right_one]
  let φ := (MvPolynomial.symmetricSubalgebra (Fin 0) R).val.comp (specialize R 0)
  have heq : MvPolynomial.constantCoeff.comp (powerSumAlgEquiv R).symm.toRingHom =
      MvPolynomial.constantCoeff.comp φ.toRingHom := by
    apply power_ringHom_ext
    · intro r
      change MvPolynomial.constantCoeff ((powerSumAlgEquiv R).symm (MvPolynomial.C r)) =
        MvPolynomial.constantCoeff (φ (MvPolynomial.C r))
      rw [show (powerSumAlgEquiv R).symm (MvPolynomial.C r) = MvPolynomial.C r from
        (powerSumAlgEquiv R).symm.commutes r,
        show φ (MvPolynomial.C r) = MvPolynomial.C r from φ.commutes r]
      simp only [MvPolynomial.constantCoeff_C]
    · intro k
      change MvPolynomial.constantCoeff ((powerSumAlgEquiv R).symm (powerSum R k)) =
        MvPolynomial.constantCoeff (specialize R 0 (powerSum R k)).val
      rw [powerSumAlgEquiv_symm_powerSum, specialize_powerSum]
      simp [MvPolynomial.psum]
  exact DFunLike.congr_fun heq f

end SymmetricFunction
end LeanSF
