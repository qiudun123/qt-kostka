module

public import Mathlib.Order.Extension.Linear
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! A finite matrix supported on a partial order has the product of its actual diagonal linear factors as characteristic polynomial. -/

@[expose] public section

namespace LeanSF

theorem charpoly_eq_prod_of_poset_support {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [PartialOrder ι] [CommRing R] (M : Matrix ι ι R)
    (hM : ∀ i j, M i j ≠ 0 → j ≤ i) :
    M.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (M i i)) := by
  let b : ι →o LinearExtension ι := toLinearExtension
  let : Fintype (LinearExtension ι) := (inferInstance : Fintype ι)
  let : DecidableEq (LinearExtension ι) := (inferInstance : DecidableEq ι)
  let A : Matrix (LinearExtension ι) (LinearExtension ι) R := fun i j => M i j
  have hA : A.IsLowerTriangular := by
    intro i j hij
    by_contra hne
    have h : b j ≤ b i := b.monotone (hM i j hne)
    exact (not_le_of_gt hij) h
  have h := Matrix.charpoly_of_isUpperTriangular A.transpose hA.transpose
  rw [Matrix.charpoly_transpose A] at h
  simp only [Matrix.transpose_apply] at h
  simpa only [A, LinearExtension] using h

end LeanSF
