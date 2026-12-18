module

public import SymmetricFunctions.AlphabetConvolution
public import Mathlib.LinearAlgebra.Matrix.Block

/-! A denominator-free complete-function factorization of finite power alternants. -/

@[expose] public section

namespace LeanSF.AlphabetSeries

noncomputable def completeAlternantMatrix {N : ℕ} {R : Type*} [CommRing R]
    (a : Fin N → R) (r : Fin N → ℕ) : Matrix (Fin N) (Fin N) R :=
  fun i j => completeSumInt a ((r i : ℤ) - (j.rev : ℕ))

noncomputable def eraseElementaryMatrix {N : ℕ} {R : Type*} [CommRing R]
    (a : Fin N → R) : Matrix (Fin N) (Fin N) R :=
  fun j k => (-1 : R) ^ (j.rev : ℕ) *
    ((Finset.univ.erase k).val.map a).esymm (j.rev : ℕ)

def powerAlternantMatrix {N : ℕ} {R : Type*} [CommRing R]
    (a : Fin N → R) (r : Fin N → ℕ) : Matrix (Fin N) (Fin N) R :=
  fun i j => a j ^ r i

theorem completeAlternantMatrix_mul_eraseElementaryMatrix
    {N : ℕ} {R : Type*} [CommRing R] (a : Fin N → R) (r : Fin N → ℕ) :
    completeAlternantMatrix a r * eraseElementaryMatrix a = powerAlternantMatrix a r := by
  classical
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, completeAlternantMatrix, eraseElementaryMatrix,
    powerAlternantMatrix]
  let f : Fin N → R := fun k => ((-1 : R) ^ (k : ℕ) *
    ((Finset.univ.erase j).val.map a).esymm k) * completeSumInt a ((r i : ℤ) - k)
  calc
    _ = ∑ k : Fin N, f k.rev := by
      apply Finset.sum_congr rfl
      intro k _
      exact mul_comm _ _
    _ = ∑ k : Fin N, f k := by
      apply Fintype.sum_equiv Fin.revPerm
      intro k
      rfl
    _ = a j ^ r i := erase_elementary_completeInt_convolution a j (r i)

theorem det_completeAlternantMatrix_staircase
    {N : ℕ} {R : Type*} [CommRing R] (a : Fin N → R) :
    (completeAlternantMatrix a (fun i => (i.rev : ℕ))).det = 1 := by
  classical
  have ht : (completeAlternantMatrix a (fun i => (i.rev : ℕ))).IsUpperTriangular := by
    intro i j hij
    change completeSumInt a (((i.rev : ℕ) : ℤ) - (j.rev : ℕ)) = 0
    apply completeSumInt_of_neg
    have hi := i.isLt
    have hj := j.isLt
    change (j : ℕ) < (i : ℕ) at hij
    simp only [Fin.rev, Fin.val_mk]
    omega
  rw [Matrix.det_of_isUpperTriangular ht]
  apply Finset.prod_eq_one
  intro i _
  change completeSumInt a (((i.rev : ℕ) : ℤ) - (i.rev : ℕ)) = 1
  rw [sub_self, ← Int.natCast_zero, completeSumInt_natCast, completeSum_zero]

theorem det_eraseElementaryMatrix {N : ℕ} {R : Type*} [CommRing R]
    (a : Fin N → R) :
    (eraseElementaryMatrix a).det =
      (powerAlternantMatrix a (fun i => (i.rev : ℕ))).det := by
  have h := congrArg Matrix.det
    (completeAlternantMatrix_mul_eraseElementaryMatrix a (fun i => (i.rev : ℕ)))
  simpa only [Matrix.det_mul, det_completeAlternantMatrix_staircase, one_mul] using h

theorem det_completeAlternantMatrix_mul_staircase
    {N : ℕ} {R : Type*} [CommRing R] (a : Fin N → R) (r : Fin N → ℕ) :
    (completeAlternantMatrix a r).det *
      (powerAlternantMatrix a (fun i => (i.rev : ℕ))).det =
        (powerAlternantMatrix a r).det := by
  rw [← det_eraseElementaryMatrix, ← Matrix.det_mul,
    completeAlternantMatrix_mul_eraseElementaryMatrix]

end LeanSF.AlphabetSeries
