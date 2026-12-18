module

public import Mathlib.LinearAlgebra.Determinant

/-! A finite biorthogonal family with as many vectors as an existing basis is a basis. -/

@[expose] public section

open Module

namespace LeanSF

theorem isUnit_basis_det_of_biorthogonal {ι R M : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [AddCommGroup M] [Module R M] (b : Basis ι R M)
    (v : ι → M) (ℓ : ι → M →ₗ[R] R)
    (h : ∀ i j, ℓ i (v j) = if i = j then 1 else 0) : IsUnit (b.det v) := by
  classical
  let C : Matrix ι ι R := fun i j => ℓ i (b j)
  have hleft : C * b.toMatrix v = 1 := by
    ext i j
    change (∑ k, ℓ i (b k) * b.repr (v j) k) = if i = j then 1 else 0
    calc
      _ = ∑ k, b.repr (v j) k * ℓ i (b k) := by
        apply Finset.sum_congr rfl
        intro k _
        exact mul_comm _ _
      _ = ℓ i (v j) := by
        simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (ℓ i) (b.sum_repr (v j))
      _ = _ := h i j
  rw [Basis.det_apply]
  exact Matrix.isUnit_det_of_left_inverse hleft

noncomputable def basisOfBiorthogonal {ι R M : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [AddCommGroup M] [Module R M] (b : Basis ι R M)
    (v : ι → M) (ℓ : ι → M →ₗ[R] R)
    (h : ∀ i j, ℓ i (v j) = if i = j then 1 else 0) : Basis ι R M := by
  have hb := b.is_basis_iff_det.mpr (isUnit_basis_det_of_biorthogonal b v ℓ h)
  exact Basis.mk hb.1 hb.2.ge

theorem basisOfBiorthogonal_apply {ι R M : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [AddCommGroup M] [Module R M] (b : Basis ι R M)
    (v : ι → M) (ℓ : ι → M →ₗ[R] R)
    (h : ∀ i j, ℓ i (v j) = if i = j then 1 else 0) (i : ι) :
    basisOfBiorthogonal b v ℓ h i = v i := by
  unfold basisOfBiorthogonal
  exact Basis.mk_apply _ _ i

theorem basisOfBiorthogonal_repr {ι R M : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [AddCommGroup M] [Module R M] (b : Basis ι R M)
    (v : ι → M) (ℓ : ι → M →ₗ[R] R)
    (h : ∀ i j, ℓ i (v j) = if i = j then 1 else 0) (x : M) (i : ι) :
    (basisOfBiorthogonal b v ℓ h).repr x i = ℓ i x := by
  classical
  let b' := basisOfBiorthogonal b v ℓ h
  have heq : b'.coord i = ℓ i := by
    apply b'.ext
    intro j
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    change (if j = i then 1 else 0) = ℓ i (basisOfBiorthogonal b v ℓ h j)
    rw [basisOfBiorthogonal_apply, h i j]
    simp only [eq_comm]
  exact DFunLike.congr_fun heq x

end LeanSF
