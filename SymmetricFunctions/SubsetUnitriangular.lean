module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-! Unitriangular finite-subset coordinates give a genuine basis, without choosing a total order on subsets. -/

@[expose] public section

namespace LeanSF.SubsetUnitriangular

open Module

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

theorem det_eq_one (M : Matrix (Finset ι) (Finset ι) R)
    (hzero : ∀ B I, ¬ B ⊆ I → M B I = 0) (hdiag : ∀ I, M I I = 1) : M.det = 1 := by
  classical
  have ht : M.BlockTriangular Finset.card := by
    intro B I h
    apply hzero
    intro hs
    exact (not_le_of_gt h) (Finset.card_le_card hs)
  have hb (k : ℕ) : M.toSquareBlock Finset.card k = 1 := by
    apply Matrix.ext
    intro B I
    change M B.val I.val = (1 : Matrix {s : Finset ι // s.card = k} _ R) B I
    by_cases hBI : B = I
    · subst I
      simp [hdiag]
    · have hs : ¬ B.val ⊆ I.val := by
        intro hs
        apply hBI
        apply Subtype.ext
        apply Finset.eq_of_subset_of_card_le hs
        exact le_of_eq (I.property.trans B.property.symm)
      simp [hzero _ _ hs, hBI]
  rw [ht.det]
  simp_rw [hb, Matrix.det_one]
  simp

noncomputable def basis (M : Matrix (Finset ι) (Finset ι) R)
    (hzero : ∀ B I, ¬ B ⊆ I → M B I = 0) (hdiag : ∀ I, M I I = 1) :
    Basis (Finset ι) R (Finset ι →₀ R) :=
  Finsupp.basisSingleOne.map (M.toLinearEquiv Finsupp.basisSingleOne
    (by rw [det_eq_one M hzero hdiag]; exact isUnit_one))

theorem basis_apply (M : Matrix (Finset ι) (Finset ι) R)
    (hzero : ∀ B I, ¬ B ⊆ I → M B I = 0) (hdiag : ∀ I, M I I = 1) (I : Finset ι) :
    basis M hzero hdiag I = ∑ B, M B I • Finsupp.single B 1 := by
  simp only [basis, Basis.map_apply, Matrix.toLinearEquiv_apply]
  rw [Matrix.toLin_self]
  simp

end LeanSF.SubsetUnitriangular
