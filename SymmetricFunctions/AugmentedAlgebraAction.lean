module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.LinearMap.End

/-! A genuine augmented-algebra representation: usual multiplication on the augmentation ideal and the augmentation scalar on constants. -/

@[expose] public section

namespace LeanSF

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

noncomputable def augmentationConstant (ε : A →ₐ[R] R) : A →ₐ[R] A :=
  (Algebra.ofId R A).comp ε

@[simp] theorem augmentationConstant_apply (ε : A →ₐ[R] R) (g : A) :
    augmentationConstant ε g = algebraMap R A (ε g) := rfl

noncomputable def augmentationPositive (ε : A →ₐ[R] R) : Module.End R A :=
  LinearMap.id - (augmentationConstant ε).toLinearMap

@[simp] theorem augmentationPositive_apply (ε : A →ₐ[R] R) (g : A) :
    augmentationPositive ε g = g - augmentationConstant ε g := rfl

@[simp] theorem augmentationConstant_augmentation (ε : A →ₐ[R] R) (g : A) :
    ε (augmentationConstant ε g) = ε g := by
  simp only [augmentationConstant_apply, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

noncomputable def augmentationAction (ε : A →ₐ[R] R) (f : A) : Module.End R A :=
  (LinearMap.mulLeft R f).comp (augmentationPositive ε) + (ε f) • (augmentationConstant ε).toLinearMap

@[simp] theorem augmentationAction_apply (ε : A →ₐ[R] R) (f g : A) :
    augmentationAction ε f g = f * augmentationPositive ε g + (ε f) • augmentationConstant ε g := rfl

theorem augmentationAction_augmentation (ε : A →ₐ[R] R) (f g : A) :
    ε (augmentationAction ε f g) = ε f * ε g := by
  rw [augmentationAction_apply, augmentationPositive_apply, map_add, map_mul, map_sub, map_smul,
    augmentationConstant_augmentation, sub_self, mul_zero, zero_add, smul_eq_mul]

theorem augmentationAction_constant (ε : A →ₐ[R] R) (f g : A) :
    augmentationConstant ε (augmentationAction ε f g) = (ε f) • augmentationConstant ε g := by
  rw [augmentationConstant_apply, augmentationAction_augmentation, map_mul,
    augmentationConstant_apply, Algebra.smul_def]

theorem augmentationAction_positive (ε : A →ₐ[R] R) (f g : A) :
    augmentationPositive ε (augmentationAction ε f g) = f * augmentationPositive ε g := by
  rw [augmentationPositive_apply, augmentationAction_constant, augmentationAction_apply,
    add_sub_cancel_right]

noncomputable def augmentationActionAlgHom (ε : A →ₐ[R] R) : A →ₐ[R] Module.End R A where
  toFun := augmentationAction ε
  map_zero' := by
    apply LinearMap.ext
    intro g
    simp only [augmentationAction_apply, map_zero, zero_mul, zero_smul, add_zero, LinearMap.zero_apply]
  map_one' := by
    apply LinearMap.ext
    intro g
    simp only [augmentationAction_apply, map_one, one_mul, one_smul, Module.End.one_apply,
      augmentationPositive_apply, sub_add_cancel]
  map_add' f h := by
    apply LinearMap.ext
    intro g
    simp only [augmentationAction_apply, map_add, add_mul, add_smul, LinearMap.add_apply]
    ac_rfl
  map_mul' f h := by
    apply LinearMap.ext
    intro g
    change augmentationAction ε (f * h) g = augmentationAction ε f (augmentationAction ε h g)
    rw [augmentationAction_apply ε f (augmentationAction ε h g), augmentationAction_positive,
      augmentationAction_constant, augmentationAction_apply, map_mul, smul_smul, mul_assoc]
  commutes' r := by
    apply LinearMap.ext
    intro g
    simp only [augmentationAction_apply, augmentationPositive_apply, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply, Module.algebraMap_end_apply, Algebra.smul_def]
    rw [mul_sub, sub_add_cancel]

theorem augmentationAction_of_augmentation_zero (ε : A →ₐ[R] R) (f g : A) (hg : ε g = 0) :
    augmentationAction ε f g = f * g := by
  simp only [augmentationAction_apply, augmentationPositive_apply, augmentationConstant_apply,
    hg, map_zero, sub_zero, smul_zero, add_zero]

@[simp] theorem augmentationAction_one_input (ε : A →ₐ[R] R) (f : A) :
    augmentationAction ε f 1 = algebraMap R A (ε f) := by
  simp only [augmentationAction_apply, augmentationPositive_apply,
    map_one, sub_self, mul_zero, zero_add, Algebra.smul_def, mul_one]

end LeanSF
