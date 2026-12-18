module

public import SymmetricFunctions.PowerSumCoordinates

/-! Ring homomorphisms are determined by coefficients and actual positive power sums. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

@[simp] theorem positivePowerSumAlgEquiv_C (R : Type*) [CommRing R] [Algebra ℚ R] (r : R) :
    positivePowerSumAlgEquiv R (MvPolynomial.C r) = MvPolynomial.C r :=
  (positivePowerSumAlgEquiv R).commutes r

@[simp] theorem positivePowerSumAlgEquiv_symm_C (R : Type*) [CommRing R] [Algebra ℚ R] (r : R) :
    (positivePowerSumAlgEquiv R).symm (MvPolynomial.C r) = MvPolynomial.C r :=
  (positivePowerSumAlgEquiv R).symm.commutes r

theorem power_ringHom_ext {R S : Type*} [CommRing R] [Algebra ℚ R] [Semiring S]
    {f g : SymmetricFunction R →+* S}
    (hC : ∀ r : R, f (MvPolynomial.C r) = g (MvPolynomial.C r))
    (hp : ∀ k : ℕ+, f (powerSum R k) = g (powerSum R k)) : f = g := by
  have hc : f.comp (positivePowerSumAlgEquiv R).toRingHom =
      g.comp (positivePowerSumAlgEquiv R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change f (positivePowerSumAlgEquiv R (MvPolynomial.C r)) =
        g (positivePowerSumAlgEquiv R (MvPolynomial.C r))
      rw [positivePowerSumAlgEquiv_C]
      exact hC r
    · intro k
      change f (positivePowerSumAlgEquiv R (MvPolynomial.X k)) =
        g (positivePowerSumAlgEquiv R (MvPolynomial.X k))
      rw [positivePowerSumAlgEquiv_X]
      exact hp k
  apply RingHom.ext
  intro x
  have hx := DFunLike.congr_fun hc ((positivePowerSumAlgEquiv R).symm x)
  change f (positivePowerSumAlgEquiv R ((positivePowerSumAlgEquiv R).symm x)) =
    g (positivePowerSumAlgEquiv R ((positivePowerSumAlgEquiv R).symm x)) at hx
  simpa only [AlgEquiv.apply_symm_apply] using hx

end LeanSF.SymmetricFunction
