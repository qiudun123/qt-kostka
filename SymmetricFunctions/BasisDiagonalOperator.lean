module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.LinearAlgebra.BilinearMap

/-! Genuine diagonal linear operators on an arbitrary basis, with algebra and unit-inverse interfaces. -/

@[expose] public section

namespace LeanSF

variable {R V ι : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

noncomputable def basisDiagonalOperator (b : Module.Basis ι R V) (a : ι → R) : Module.End R V :=
  b.constr R (fun i => a i • b i)

@[simp] theorem basisDiagonalOperator_basis (b : Module.Basis ι R V) (a : ι → R) (i : ι) :
    basisDiagonalOperator b a (b i) = a i • b i := b.constr_basis R _ i

theorem basisDiagonalOperator_one (b : Module.Basis ι R V) :
    basisDiagonalOperator b (fun _ => 1) = 1 := by
  apply b.ext
  intro i
  simp only [basisDiagonalOperator_basis, one_smul, Module.End.one_apply]

theorem basisDiagonalOperator_zero (b : Module.Basis ι R V) :
    basisDiagonalOperator b (fun _ => 0) = 0 := by
  apply b.ext
  intro i
  simp only [basisDiagonalOperator_basis, zero_smul, LinearMap.zero_apply]

theorem basisDiagonalOperator_add (b : Module.Basis ι R V) (a c : ι → R) :
    basisDiagonalOperator b (a + c) = basisDiagonalOperator b a + basisDiagonalOperator b c := by
  apply b.ext
  intro i
  simp only [basisDiagonalOperator_basis, Pi.add_apply, add_smul, LinearMap.add_apply]

theorem basisDiagonalOperator_mul (b : Module.Basis ι R V) (a c : ι → R) :
    basisDiagonalOperator b (a * c) = basisDiagonalOperator b a * basisDiagonalOperator b c := by
  apply b.ext
  intro i
  simp only [basisDiagonalOperator_basis, Pi.mul_apply, Module.End.mul_apply, map_smul,
    smul_smul, mul_comm]

theorem basisDiagonalOperator_commute (b : Module.Basis ι R V) (a c : ι → R) :
    Commute (basisDiagonalOperator b a) (basisDiagonalOperator b c) := by
  change basisDiagonalOperator b a * basisDiagonalOperator b c = _
  rw [← basisDiagonalOperator_mul, ← basisDiagonalOperator_mul, mul_comm]

theorem basisDiagonalOperator_adjoint (b : Module.Basis ι R V) (B : V →ₗ[R] V →ₗ[R] R)
    (hB : ∀ i j, i ≠ j → B (b i) (b j) = 0) (a : ι → R) (v w : V) :
    B (basisDiagonalOperator b a v) w = B v (basisDiagonalOperator b a w) := by
  have h : B.compl₁₂ (basisDiagonalOperator b a) LinearMap.id =
      B.compl₁₂ LinearMap.id (basisDiagonalOperator b a) := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    simp only [LinearMap.compl₁₂_apply, LinearMap.id_apply, basisDiagonalOperator_basis,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst j
      rfl
    · rw [hB i j hij, mul_zero, mul_zero]
  exact DFunLike.congr_fun (DFunLike.congr_fun h v) w

noncomputable def basisDiagonalAlgHom (b : Module.Basis ι R V) :
    (ι → R) →ₐ[R] Module.End R V where
  toFun := basisDiagonalOperator b
  map_one' := basisDiagonalOperator_one b
  map_zero' := basisDiagonalOperator_zero b
  map_add' := basisDiagonalOperator_add b
  map_mul' := basisDiagonalOperator_mul b
  commutes' r := by
    apply b.ext
    intro i
    simp only [basisDiagonalOperator_basis, Pi.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, Module.algebraMap_end_apply]

noncomputable def basisDiagonalEquiv (b : Module.Basis ι R V) (u : ι → Rˣ) : V ≃ₗ[R] V :=
  LinearEquiv.ofLinearMap (f := basisDiagonalOperator b (fun i => (u i : R)))
    (g := basisDiagonalOperator b (fun i => ((u i)⁻¹ : Rˣ)))
    (by
      apply b.ext
      intro i
      simp only [LinearMap.comp_apply, basisDiagonalOperator_basis, map_smul,
        smul_smul, Units.inv_mul, one_smul, LinearMap.id_apply])
    (by
      apply b.ext
      intro i
      simp only [LinearMap.comp_apply, basisDiagonalOperator_basis, map_smul,
        smul_smul, Units.mul_inv, one_smul, LinearMap.id_apply])

@[simp] theorem basisDiagonalEquiv_apply (b : Module.Basis ι R V) (u : ι → Rˣ) (v : V) :
    basisDiagonalEquiv b u v = basisDiagonalOperator b (fun i => (u i : R)) v := rfl

@[simp] theorem basisDiagonalEquiv_symm_apply (b : Module.Basis ι R V) (u : ι → Rˣ) (v : V) :
    (basisDiagonalEquiv b u).symm v = basisDiagonalOperator b (fun i => ((u i)⁻¹ : Rˣ)) v := rfl

end LeanSF
