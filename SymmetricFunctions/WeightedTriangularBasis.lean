module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Determinant

/-! Unitriangular changes of a finite basis, with blocks indexed by any linear order. -/

@[expose] public section

open Module

namespace LeanSF

theorem weightedTriangular_det_one {ι α R : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder α] [CommRing R] (w : ι → α) (A : Matrix ι ι R)
    (hA : ∀ i j, w j ≤ w i → A i j = if i = j then 1 else 0) : A.det = 1 := by
  classical
  have htri : A.BlockTriangular w := by
    intro i j hij
    have hne : i ≠ j := by
      intro heq
      subst j
      exact (lt_irrefl _ hij)
    rw [hA i j hij.le, ite_eq_right hne]
  have hblock : ∀ a, A.toSquareBlock w a = 1 := by
    intro a
    ext i j
    change A i.val j.val = if i = j then 1 else 0
    rw [hA i.val j.val (by rw [i.property, j.property])]
    simp only [Subtype.ext_iff]
  rw [htri.det]
  apply Finset.prod_eq_one
  intro a _
  rw [hblock a, Matrix.det_one]

theorem basis_det_one_of_weightedTriangular {ι α R M : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder α] [CommRing R] [AddCommGroup M] [Module R M]
    (b : Basis ι R M) (v : ι → M) (w : ι → α)
    (h : ∀ i j, w j ≤ w i → b.repr (v i) j = if i = j then 1 else 0) : b.det v = 1 := by
  rw [Basis.det_apply, ← Matrix.det_transpose]
  apply weightedTriangular_det_one w
  intro i j hij
  exact h i j hij

noncomputable def basisOfWeightedTriangular {ι α R M : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder α] [CommRing R] [AddCommGroup M] [Module R M]
    (b : Basis ι R M) (v : ι → M) (w : ι → α)
    (h : ∀ i j, w j ≤ w i → b.repr (v i) j = if i = j then 1 else 0) : Basis ι R M := by
  have hd : IsUnit (b.det v) := by
    rw [basis_det_one_of_weightedTriangular b v w h]
    exact isUnit_one
  have hb := b.is_basis_iff_det.mpr hd
  exact Basis.mk hb.1 hb.2.ge

theorem basisOfWeightedTriangular_apply {ι α R M : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder α] [CommRing R] [AddCommGroup M] [Module R M]
    (b : Basis ι R M) (v : ι → M) (w : ι → α)
    (h : ∀ i j, w j ≤ w i → b.repr (v i) j = if i = j then 1 else 0) (i : ι) :
    basisOfWeightedTriangular b v w h i = v i := by
  unfold basisOfWeightedTriangular
  exact Basis.mk_apply _ _ i

end LeanSF
