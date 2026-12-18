module

public import SymmetricFunctions.PowerCoordinatePerp

/-!
# Hall adjoints of multiplication

`perp R f` is the operator `f^⊥` adjoint to multiplication by `f` for the
ordinary Hall form.  It is constructed in power coordinates and transported
to stable elementary coordinates over a commutative `ℚ`-algebra.

The adjunction characterizes the operator uniquely.  Scalars act by scalar
multiplication, and adjoints reverse the order of a product; because stable
functions commute, their multiplication adjoints commute as well.
-/

@[expose] public section

namespace LeanSF.SymmetricFunction

/-- The Hall adjoint `f^⊥` of multiplication by `f`, linear in both the parameter and the input. It
is defined over a commutative `ℚ`-algebra in the stable model. -/
noncomputable def perp (R : Type*) [CommRing R] [Algebra ℚ R] :
    SymmetricFunction R →ₗ[R] SymmetricFunction R →ₗ[R] SymmetricFunction R where
  toFun f := (powerSumAlgEquiv R).toLinearEquiv.toLinearMap.comp
    ((powerCoordinatePerp R ((powerSumAlgEquiv R).symm f)).comp
      (powerSumAlgEquiv R).symm.toLinearEquiv.toLinearMap)
  map_add' f g := by
    apply LinearMap.ext
    intro h
    simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
  map_smul' r f := by
    apply LinearMap.ext
    intro g
    simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- Compute `f^⊥ g` in power coordinates, then return to the elementary-coordinate stable algebra. -/
theorem perp_apply (R : Type*) [CommRing R] [Algebra ℚ R] (f g : SymmetricFunction R) :
    perp R f g = powerSumAlgEquiv R (powerCoordinatePerp R ((powerSumAlgEquiv R).symm f)
      ((powerSumAlgEquiv R).symm g)) := rfl

/-- The defining Hall adjunction: `⟨f h,g⟩ = ⟨h,f^⊥ g⟩` for arbitrary stable functions. -/
theorem perp_adjoint (R : Type*) [CommRing R] [Algebra ℚ R] (f h g : SymmetricFunction R) :
    hallForm R (f * h) g = hallForm R h (perp R f g) := by
  rw [hallForm_apply, map_mul, powerCoordinatePerp_adjoint, hallForm_apply, perp_apply,
    AlgEquiv.symm_apply_apply]

/-- Any linear operator satisfying the Hall adjunction for multiplication by `f` is `perp R f`. -/
theorem perp_unique (R : Type*) [CommRing R] [Algebra ℚ R] (f : SymmetricFunction R)
    (A : SymmetricFunction R →ₗ[R] SymmetricFunction R)
    (hA : ∀ h g, hallForm R (f * h) g = hallForm R h (A g)) : perp R f = A := by
  apply LinearMap.ext
  intro g
  apply hallForm_right_ext R
  intro h
  rw [← perp_adjoint, hA h g]

/-- The Hall adjoint of multiplication by zero is the zero operator. -/
@[simp] theorem perp_zero (R : Type*) [CommRing R] [Algebra ℚ R] : perp R 0 = 0 := map_zero _

/-- The Hall adjoint of multiplication by `1` is the identity operator. -/
@[simp] theorem perp_one (R : Type*) [CommRing R] [Algebra ℚ R] : perp R 1 = LinearMap.id := by
  apply perp_unique R
  intro h g
  rw [one_mul, LinearMap.id_apply]

/-- The Hall adjoint of multiplication by a coefficient `r` is scalar multiplication by `r`. -/
theorem perp_C (R : Type*) [CommRing R] [Algebra ℚ R] (r : R) :
    perp R (MvPolynomial.C r) = r • LinearMap.id := by
  have hr : (MvPolynomial.C r : SymmetricFunction R) = r • (1 : SymmetricFunction R) := by
    rw [Algebra.smul_def, mul_one]
    rfl
  rw [hr, map_smul, perp_one]

/-- The multiplication adjoint of `f*g` is `g^⊥` after `f^⊥`, recording the reversed composition
order of adjoints. -/
theorem perp_mul (R : Type*) [CommRing R] [Algebra ℚ R] (f g : SymmetricFunction R) :
    perp R (f * g) = (perp R g).comp (perp R f) := by
  apply perp_unique R
  intro h y
  calc
    hallForm R ((f * g) * h) y = hallForm R (f * (g * h)) y := by rw [mul_assoc]
    _ = hallForm R (g * h) (perp R f y) := perp_adjoint R f (g * h) y
    _ = hallForm R h (perp R g (perp R f y)) := perp_adjoint R g h (perp R f y)
    _ = _ := rfl

/-- Hall multiplication adjoints commute with one another, as follows from commutativity of stable
multiplication. -/
theorem perp_commute (R : Type*) [CommRing R] [Algebra ℚ R] (f g : SymmetricFunction R) :
    Function.Commute (perp R f) (perp R g) := by
  have h : (perp R f).comp (perp R g) = (perp R g).comp (perp R f) := by
    rw [← perp_mul, ← perp_mul, mul_comm]
  intro x
  exact LinearMap.congr_fun h x

end LeanSF.SymmetricFunction
