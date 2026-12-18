module

public import Papers.QtKostka.ParabolicMaps

/-!
# The induced representation as a balanced tensor product

Start with the scalar tensor product of the presented algebra and
the character module. Quotient by the balancing relations for each
element of the parabolic algebra, which need not be commutative.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke TensorProduct

-- Use the additive structure inherited from the quotient ring on both sides.
attribute [-instance] RingQuot.instAddCommMonoid RingQuot.instSemiring

variable {n k : ℕ} {α : Fin k → ℕ} {R V : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] {t : R}

/-- Move an arbitrary parabolic element to the character factor. -/
def inductionRelations (n : ℕ) (α : Fin k → ℕ) (t : R) :
    Submodule R (TensorProduct R (Hecke n t) R) :=
  Submodule.span R {p | ∃ x b : Hecke n t, b ∈ parabolic n α t ∧ ∃ a : R,
    p = (x * b) ⊗ₜ[R] a - x ⊗ₜ[R] (trivialCharacter n t b * a)}

/-- The tensor product of the right parabolic module H with the left character module. -/
abbrev InducedModule (n : ℕ) (α : Fin k → ℕ) (t : R) :=
  (TensorProduct R (Hecke n t) R) ⧸ inductionRelations n α t

/-- The bilinear pure tensor operation with values in the induced module. -/
noncomputable def inducedTensor (α : Fin k → ℕ) (n : ℕ) (t : R) :
    Hecke n t →ₗ[R] R →ₗ[R] InducedModule n α t :=
  (TensorProduct.mk R (Hecke n t) R).compr₂ (inductionRelations n α t).mkQ

/-- A tensor with second component a is a times the tensor with second component one. -/
theorem inducedTensor_scalar (α : Fin k → ℕ) (x : Hecke n t) (a : R) :
    inducedTensor α n t x a = a • inducedTensor α n t x 1 :=
  scalarMap_apply _ a

/-- The exact balancing condition over the full parabolic subalgebra. -/
def ParabolicBalanced (α : Fin k → ℕ) (F : Hecke n t →ₗ[R] R →ₗ[R] V) : Prop :=
  ∀ x b, b ∈ parabolic n α t → ∀ a, F (x*b) a = F x (trivialCharacter n t b * a)

/-- The universal pure tensor is balanced. -/
theorem inducedTensor_balanced (α : Fin k → ℕ) (n : ℕ) (t : R) :
    ParabolicBalanced α (inducedTensor α n t) := by
  intro x b hb a
  exact (Submodule.Quotient.eq (inductionRelations n α t)).mpr
    (Submodule.subset_span ⟨x,b,hb,a,rfl⟩)

/-- A balanced bilinear map factors through the prescribed tensor quotient. -/
noncomputable def inducedLift {F : Hecke n t →ₗ[R] R →ₗ[R] V} (h : ParabolicBalanced α F) :
    InducedModule n α t →ₗ[R] V :=
  (inductionRelations n α t).liftQ (TensorProduct.lift F) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,b,hb,a,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul, h x b hb, sub_self])

/-- The factorization agrees on every pure tensor. -/
theorem inducedLift_apply {F : Hecke n t →ₗ[R] R →ₗ[R] V} (h : ParabolicBalanced α F)
    (x : Hecke n t) (a : R) : inducedLift h (inducedTensor α n t x a) = F x a := by
  rw [inducedLift, inducedTensor, LinearMap.compr₂_apply, TensorProduct.mk_apply,
    Submodule.mkQ_apply, Submodule.liftQ_apply, TensorProduct.lift.tmul]

/-- Uniqueness already follows from agreement on all x tensor one. -/
theorem induced_ext {f g : InducedModule n α t →ₗ[R] V}
    (h : ∀ x, f (inducedTensor α n t x 1) = g (inducedTensor α n t x 1)) :
    f = g := by
  have he : f.comp (inductionRelations n α t).mkQ = g.comp (inductionRelations n α t).mkQ := by
    apply TensorProduct.ext'
    intro x a
    change f (inducedTensor α n t x a) = g (inducedTensor α n t x a)
    rw [inducedTensor_scalar, map_smul, map_smul, h]
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (inductionRelations n α t).mkQ_surjective z
  exact DFunLike.congr_fun he x

end LeanSF.QtKostka
