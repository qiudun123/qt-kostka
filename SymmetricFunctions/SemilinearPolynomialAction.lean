module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! Polynomial functional calculus commutes with actual semilinear intertwiners. -/

@[expose] public section

namespace LeanSF

variable {R S V W : Type*} [CommSemiring R] [CommSemiring S]
  [AddCommMonoid V] [AddCommMonoid W] [Module R V] [Module S W]

theorem semilinear_intertwines_pow (φ : R →+* S) (L : V →ₛₗ[φ] W)
    (A : Module.End R V) (B : Module.End S W)
    (h : ∀ v, L (A v) = B (L v)) (k : ℕ) (v : V) :
    L ((A ^ k) v) = (B ^ k) (L v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]

theorem semilinear_aeval_apply (φ : R →+* S) (L : V →ₛₗ[φ] W)
    (A : Module.End R V) (B : Module.End S W)
    (h : ∀ v, L (A v) = B (L v)) (p : Polynomial R) (v : V) :
    L (Polynomial.aeval A p v) = Polynomial.aeval B (p.map φ) (L v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, LinearMap.add_apply, hp, hq]
  | monomial k r =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Module.End.mul_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, L.map_smulₛₗ,
      semilinear_intertwines_pow φ L A B h]

end LeanSF
