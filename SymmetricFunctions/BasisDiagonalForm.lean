module

public import SymmetricFunctions.DiagonalPairing

/-! Diagonal bilinear forms in an arbitrary basis, with no finiteness assumption on the index. -/

@[expose] public section

open Module

namespace LeanSF

noncomputable def basisDiagonalForm {R V ι : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] (b : Basis ι R V) (w : ι → R) : LinearMap.BilinForm R V :=
  b.constr R (fun i => w i • b.coord i)

theorem basisDiagonalForm_basis_left {R V ι : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] (b : Basis ι R V) (w : ι → R) (i : ι) (x : V) :
    basisDiagonalForm b w (b i) x = w i * b.repr x i := by
  simp only [basisDiagonalForm, Basis.constr_basis, LinearMap.smul_apply,
    Basis.coord_apply, smul_eq_mul]

theorem basisDiagonalForm_basis {R V ι : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] [DecidableEq ι] (b : Basis ι R V) (w : ι → R) (i j : ι) :
    basisDiagonalForm b w (b i) (b j) = if i = j then w i else 0 := by
  classical
  rw [basisDiagonalForm_basis_left, Basis.repr_self, Finsupp.single_apply]
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Ne.symm h]

theorem basisDiagonalForm_isSymm {R V ι : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] (b : Basis ι R V) (w : ι → R) : (basisDiagonalForm b w).IsSymm := by
  classical
  apply (LinearMap.BilinForm.isSymm_iff_basis b).mpr
  intro i j
  rw [basisDiagonalForm_basis, basisDiagonalForm_basis]
  by_cases h : i = j
  · subst j
    rfl
  · simp [h, Ne.symm h]

theorem basisDiagonalForm_basis_right {R V ι : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] (b : Basis ι R V) (w : ι → R) (x : V) (i : ι) :
    basisDiagonalForm b w x (b i) = b.repr x i * w i := by
  rw [(basisDiagonalForm_isSymm b w).eq, basisDiagonalForm_basis_left, mul_comm]

theorem basisDiagonalForm_apply {R V ι : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] (b : Basis ι R V) (w : ι → R) (x y : V) :
    basisDiagonalForm b w x y =
      ∑ i ∈ (b.repr x).support, b.repr x i * w i * b.repr y i := by
  simp only [basisDiagonalForm, Basis.constr_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, Basis.coord_apply, smul_eq_mul, mul_assoc]

theorem basisDiagonalForm_eq_diagonalPairing {R V ι : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] [Fintype ι] [DecidableEq ι] (b : Basis ι R V) (w : ι → R) :
    basisDiagonalForm b w = diagonalPairing b w := by
  apply b.ext
  intro i
  apply b.ext
  intro j
  rw [basisDiagonalForm_basis, diagonalPairing_basis]

end LeanSF
