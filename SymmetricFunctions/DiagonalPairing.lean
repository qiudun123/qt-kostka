module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Symmetric nondegenerate diagonal pairings in any finite basis. -/

@[expose] public section

open Module

namespace LeanSF

noncomputable def diagonalPairing {R V ι : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] [Fintype ι] [DecidableEq ι] (b : Basis ι R V) (w : ι → R) :
    LinearMap.BilinForm R V := Matrix.toBilin b (Matrix.diagonal w)

theorem diagonalPairing_toMatrix {R V ι : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] [Fintype ι] [DecidableEq ι] (b : Basis ι R V) (w : ι → R) :
    LinearMap.BilinForm.toMatrix b (diagonalPairing b w) = Matrix.diagonal w :=
  LinearMap.BilinForm.toMatrix_toBilin b _

theorem diagonalPairing_basis {R V ι : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] [Fintype ι] [DecidableEq ι] (b : Basis ι R V) (w : ι → R) (i j : ι) :
    diagonalPairing b w (b i) (b j) = if i = j then w i else 0 := by
  have h := congrArg (fun m : Matrix ι ι R => m i j) (diagonalPairing_toMatrix b w)
  simpa only [LinearMap.BilinForm.toMatrix_apply, Matrix.diagonal_apply] using h

theorem diagonalPairing_isSymm {R V ι : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] [Fintype ι] [DecidableEq ι] (b : Basis ι R V) (w : ι → R) :
    (diagonalPairing b w).IsSymm :=
  (Matrix.isSymm_toBilin_iff_isSymm b).mpr (Matrix.isSymm_diagonal w)

theorem diagonalPairing_nondegenerate {R V ι : Type*} [Field R] [AddCommGroup V]
    [Module R V] [Fintype ι] [DecidableEq ι] (b : Basis ι R V) (w : ι → R)
    (hw : ∀ i, w i ≠ 0) : (diagonalPairing b w).Nondegenerate := by
  apply Matrix.Nondegenerate.toBilin _ b
  apply Matrix.Nondegenerate.of_det_ne_zero
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hw i)

end LeanSF
