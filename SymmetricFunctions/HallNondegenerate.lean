module

public import SymmetricFunctions.GlobalHall

/-! The actual full Hall form is nondegenerate over every commutative Q-algebra. -/

@[expose] public section

namespace LeanSF

theorem powerExponentZ_inv_mul (R : Type*) [CommRing R] [Algebra ℚ R] (s : ℕ →₀ ℕ) :
    algebraMap ℚ R (powerExponentZ s : ℚ)⁻¹ * (powerExponentZ s : R) = 1 := by
  have hq : (powerExponentZ s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (powerExponentZ_pos s).ne'
  have h := congrArg (algebraMap ℚ R) (inv_mul_cancel₀ hq)
  simpa only [map_mul, map_natCast, map_one] using h

theorem powerExponentZ_ratio_mul (R : Type*) [CommRing R] [Algebra ℚ R] (s t : ℕ →₀ ℕ) :
    algebraMap ℚ R ((powerExponentZ s : ℚ) * (powerExponentZ t : ℚ)⁻¹) *
      (powerExponentZ t : R) = (powerExponentZ s : R) := by
  rw [map_mul, map_natCast, mul_assoc, powerExponentZ_inv_mul, mul_one]

namespace SymmetricFunction

theorem powerCoordinateHallForm_separating (R : Type*) [CommRing R] [Algebra ℚ R]
    (f : MvPolynomial ℕ R) (h : ∀ g, powerCoordinateHallForm R f g = 0) : f = 0 := by
  apply MvPolynomial.eq_zero_iff.mpr
  intro s
  have hs := h (MvPolynomial.monomial s 1)
  rw [powerCoordinateHallForm_monomial_right, mul_comm] at hs
  have hc := congrArg (fun r : R => algebraMap ℚ R (powerExponentZ s : ℚ)⁻¹ * r) hs
  simpa only [← mul_assoc, powerExponentZ_inv_mul, one_mul, mul_zero] using hc

theorem powerCoordinateHallForm_nondegenerate (R : Type*) [CommRing R] [Algebra ℚ R] :
    (powerCoordinateHallForm R).Nondegenerate := by
  constructor
  · exact powerCoordinateHallForm_separating R
  · intro f h
    apply powerCoordinateHallForm_separating R f
    intro g
    rw [(powerCoordinateHallForm_isSymm R).eq, h]

theorem hallForm_separating (R : Type*) [CommRing R] [Algebra ℚ R]
    (f : SymmetricFunction R) (h : ∀ g, hallForm R f g = 0) : f = 0 := by
  have hz : (powerSumAlgEquiv R).symm f = 0 := by
    apply powerCoordinateHallForm_separating R
    intro g
    have hg := h (powerSumAlgEquiv R g)
    simpa only [hallForm_apply, AlgEquiv.symm_apply_apply] using hg
  apply (powerSumAlgEquiv R).symm.injective
  simpa only [map_zero] using hz

theorem hallForm_nondegenerate (R : Type*) [CommRing R] [Algebra ℚ R] :
    (hallForm R).Nondegenerate := by
  constructor
  · exact hallForm_separating R
  · intro f h
    apply hallForm_separating R f
    intro g
    rw [(hallForm_isSymm R).eq, h]

theorem hallForm_right_ext (R : Type*) [CommRing R] [Algebra ℚ R] {f g : SymmetricFunction R}
    (h : ∀ x, hallForm R x f = hallForm R x g) : f = g := by
  apply sub_eq_zero.mp
  apply (hallForm_nondegenerate R).2
  intro x
  rw [map_sub, h x, sub_self]

end SymmetricFunction
end LeanSF
