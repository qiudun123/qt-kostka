module

public import SymmetricFunctions.SchurSemantics
public import Mathlib.LinearAlgebra.Matrix.Block

/-! Jacobi–Trudi determinants with zero rows appended to the partition. -/

@[expose] public section

namespace LeanSF

def partitionPaddedRow {n : ℕ} (μ : Nat.Partition n) (i : ℕ) : ℕ :=
  (YoungDiagram.ofPartition μ).rowLen i

theorem partitionPaddedRow_antitone {n : ℕ} (μ : Nat.Partition n) :
    Antitone (partitionPaddedRow μ) := by
  intro i j hij
  exact (YoungDiagram.ofPartition μ).rowLen_anti i j hij

theorem partitionPaddedRow_fin {n : ℕ} (μ : Nat.Partition n)
    (i : Fin (partitionLength μ)) : partitionPaddedRow μ i = partitionRow μ i := rfl

theorem partitionPaddedRow_eq_zero {n : ℕ} (μ : Nat.Partition n) {i : ℕ}
    (hi : partitionLength μ ≤ i) : partitionPaddedRow μ i = 0 := by
  by_contra h
  have hp : 0 < partitionPaddedRow μ i := Nat.pos_of_ne_zero h
  have hm : (i, 0) ∈ YoungDiagram.ofPartition μ :=
    YoungDiagram.mem_iff_lt_rowLen.mpr hp
  have hl := YoungDiagram.mem_iff_lt_colLen.mp hm
  change i < partitionLength μ at hl
  omega

theorem partitionPaddedRow_injective {n N : ℕ} (μ ν : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) (hν : partitionLength ν ≤ N)
    (h : ∀ i : Fin N, partitionPaddedRow μ i = partitionPaddedRow ν i) : μ = ν := by
  have hr : ∀ i : ℕ, partitionPaddedRow μ i = partitionPaddedRow ν i := by
    intro i
    by_cases hi : i < N
    · exact h ⟨i, hi⟩
    · rw [partitionPaddedRow_eq_zero μ (by omega),
        partitionPaddedRow_eq_zero ν (by omega)]
  have hy : YoungDiagram.ofPartition μ = YoungDiagram.ofPartition ν := by
    ext c
    rcases c with ⟨i, j⟩
    change (i, j) ∈ YoungDiagram.ofPartition μ ↔ (i, j) ∈ YoungDiagram.ofPartition ν
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
    change j < partitionPaddedRow μ i ↔ j < partitionPaddedRow ν i
    rw [hr i]
  apply Nat.Partition.ext
  have hh := congrArg (fun D : YoungDiagram => (D.rowLens : Multiset ℕ)) hy
  simpa only [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq] using hh

namespace SymmetricFunction

noncomputable def jacobiTrudiMatrixAt (R : Type*) [CommRing R]
    {n : ℕ} (μ : Nat.Partition n) (N : ℕ) :
    Matrix (Fin N) (Fin N) (SymmetricFunction R) :=
  fun i j => completeInt R ((partitionPaddedRow μ i : ℤ) - (i : ℕ) + (j : ℕ))

theorem jacobiTrudiMatrixAt_length (R : Type*) [CommRing R]
    {n : ℕ} (μ : Nat.Partition n) :
    jacobiTrudiMatrixAt R μ (partitionLength μ) = jacobiTrudiMatrix R μ := rfl

theorem det_jacobiTrudiMatrixAt_succ (R : Type*) [CommRing R]
    {n : ℕ} (μ : Nat.Partition n) (N : ℕ) (hN : partitionLength μ ≤ N) :
    (jacobiTrudiMatrixAt R μ (N + 1)).det = (jacobiTrudiMatrixAt R μ N).det := by
  classical
  let A := jacobiTrudiMatrixAt R μ (N + 1)
  have hrow : partitionPaddedRow μ N = 0 := partitionPaddedRow_eq_zero μ hN
  have hdiag : A (Fin.last N) (Fin.last N) = 1 := by
    change completeInt R ((partitionPaddedRow μ N : ℤ) - N + N) = 1
    rw [hrow, sub_add_cancel, completeInt_natCast, complete_zero]
  change A.det = _
  rw [Matrix.det_succ_row A (Fin.last N), Finset.sum_eq_single (Fin.last N)]
  · rw [hdiag]
    have hsign : (-1 : SymmetricFunction R) ^ (N + N) = 1 := by
      rw [← two_mul, pow_mul]
      simp
    simp only [Fin.val_last, hsign, one_mul]
    congr 1
    apply Matrix.ext
    intro i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, A, jacobiTrudiMatrixAt,
      Fin.val_castSucc]
  · intro j _ hj
    have hjv : (j : ℕ) ≠ N := fun h => hj (Fin.ext h)
    have hjlt : (j : ℕ) < N := by have h := j.isLt; omega
    have hz : A (Fin.last N) j = 0 := by
      change completeInt R ((partitionPaddedRow μ N : ℤ) - N + (j : ℕ)) = 0
      rw [hrow]
      exact completeInt_of_neg R (by omega)
    rw [hz, mul_zero, zero_mul]
  · simp

theorem det_jacobiTrudiMatrixAt (R : Type*) [CommRing R]
    {n : ℕ} (μ : Nat.Partition n) (N : ℕ) (hN : partitionLength μ ≤ N) :
    (jacobiTrudiMatrixAt R μ N).det = schur R μ := by
  induction N, hN using Nat.le_induction with
  | base => rw [jacobiTrudiMatrixAt_length, schur]
  | succ N hN ih => rw [det_jacobiTrudiMatrixAt_succ R μ N hN, ih]

end SymmetricFunction
end LeanSF
