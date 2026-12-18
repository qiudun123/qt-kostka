module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.BilinearMap

/-! Actual transposes between dual finite bases, with proved bilinear adjunction and orthonormal eigenaction transfer. -/

@[expose] public section

namespace LeanSF

variable {R V W ι : Type*} [CommSemiring R] [AddCommMonoid V] [AddCommMonoid W]
  [Module R V] [Module R W] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem dualBasisPairing_left (b : Module.Basis ι R V) (c : Module.Basis ι R W)
    (B : V →ₗ[R] W →ₗ[R] R) (hB : ∀ i j, B (b i) (c j) = if i = j then 1 else 0)
    (i : ι) (w : W) : B (b i) w = c.repr w i := by
  have h : B (b i) = c.coord i := by
    apply c.ext
    intro j
    rw [hB, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [eq_comm]
  exact DFunLike.congr_fun h w

omit [Fintype ι] in
theorem dualBasisPairing_right (b : Module.Basis ι R V) (c : Module.Basis ι R W)
    (B : V →ₗ[R] W →ₗ[R] R) (hB : ∀ i j, B (b i) (c j) = if i = j then 1 else 0)
    (v : V) (i : ι) : B v (c i) = b.repr v i := by
  have h : B.flip (c i) = b.coord i := by
    apply b.ext
    intro j
    rw [LinearMap.flip_apply, hB, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact DFunLike.congr_fun h v

noncomputable def dualBasisTranspose (b : Module.Basis ι R V) (c : Module.Basis ι R W)
    (A : Module.End R V) : Module.End R W :=
  c.constr R (fun i => ∑ j : ι, b.repr (A (b j)) i • c j)

omit [DecidableEq ι] in
theorem dualBasisTranspose_basis (b : Module.Basis ι R V) (c : Module.Basis ι R W)
    (A : Module.End R V) (i : ι) :
    dualBasisTranspose b c A (c i) = ∑ j : ι, b.repr (A (b j)) i • c j :=
  c.constr_basis R _ i

theorem dualBasisTranspose_basis_repr (b : Module.Basis ι R V) (c : Module.Basis ι R W)
    (A : Module.End R V) (i j : ι) :
    c.repr (dualBasisTranspose b c A (c i)) j = b.repr (A (b j)) i := by
  simp [dualBasisTranspose_basis, Finsupp.single_apply]

theorem dualBasisTranspose_adjoint (b : Module.Basis ι R V) (c : Module.Basis ι R W)
    (B : V →ₗ[R] W →ₗ[R] R) (hB : ∀ i j, B (b i) (c j) = if i = j then 1 else 0)
    (A : Module.End R V) (v : V) (w : W) :
    B (A v) w = B v (dualBasisTranspose b c A w) := by
  have h : B.compl₁₂ A LinearMap.id = B.compl₁₂ LinearMap.id (dualBasisTranspose b c A) := by
    apply b.ext
    intro j
    apply c.ext
    intro i
    simp only [LinearMap.compl₁₂_apply, LinearMap.id_apply,
      dualBasisPairing_right b c B hB, dualBasisPairing_left b c B hB,
      dualBasisTranspose_basis_repr]
  exact DFunLike.congr_fun (DFunLike.congr_fun h v) w

omit [Fintype ι] in
theorem eigenaction_of_orthonormal_adjoint (b : Module.Basis ι R V)
    (B : V →ₗ[R] V →ₗ[R] R) (hB : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (A T : Module.End R V) (hAT : ∀ v w, B (A v) w = B v (T w))
    (eigenvalue : ι → R) (hT : ∀ i, T (b i) = eigenvalue i • b i) (i : ι) :
    A (b i) = eigenvalue i • b i := by
  apply b.repr.injective
  apply Finsupp.ext
  intro j
  rw [← dualBasisPairing_right b b B hB, hAT, hT, map_smul, hB]
  simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    rfl
  · simp only [hij, ite_false, mul_zero]

end LeanSF
