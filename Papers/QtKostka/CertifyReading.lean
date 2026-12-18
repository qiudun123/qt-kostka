module

public import Papers.QtKostka.ExampleDiagonal
public import Papers.QtKostka.PartitionBlocks
import Mathlib.Tactic.FinCases

/-!
# Certifying a diagram in reading order

A strictly ordered list of n genuine cells of a partition of n
already coincides with its canonical reading bijection.
This test avoids computing a choice of an order equivalence.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- Identify the row and column at every index by an explicit ordered list. -/
theorem certifyReading (lam : Nat.Partition n) (s : List ℕ)
    (hs : (ofPartition lam).rowLens = s) (r c : Fin n → ℕ)
    (hr : ∀ i, r i < s.length) (hc : ∀ i, c i < s[r i]'(hr i))
    (hle : ∀ i j, i < j → r j < r i ∨ r i = r j ∧ c i < c j) (i : Fin n) :
    rowAt lam i = r i ∧ colAt lam i = c i := by
  subst s
  have hm (j : Fin n) : (r j,c j) ∈ ofPartition lam := by
    rw [mem_iff_lt_rowLen, ← get_rowLens (h := hr j)]
    exact hc j
  let u (j : Fin n) : Cell lam := ⟨(r j,c j), hm j⟩
  let f := (reading lam).symm ∘ u
  have hf : StrictMono f := fun a b h => (position_lt_iff (u a) (u b)).mpr (hle a b h)
  have he : reading lam i = u i := by
    have hj : (reading lam).symm (u i) = i := congrFun hf.eq_id i
    exact (reading lam).symm.injective ((reading lam).symm_apply_apply i |>.trans hj.symm)
  rw [rowAt, colAt, he]
  exact ⟨rfl,rfl⟩

/-- Extract the width of a nonempty diagram from its displayed rows. -/
theorem width_of_rows (lam : Nat.Partition n) (a : ℕ) (s : List ℕ)
    (hs : (ofPartition lam).rowLens = a :: s) : width lam = a := by
  have h : 0 < (ofPartition lam).rowLens.length := by rw [hs]; exact Nat.succ_pos _
  rw [width, ← get_rowLens (h := h)]
  simp only [hs]
  rfl

/-- Column heights can be read off by counting the occurrences of each column index. -/
theorem conjugateRow_count (lam : Nat.Partition n) (j : Fin (partitionLength lam.conjugate)) :
    partitionRow lam.conjugate j = ∑ i : Fin n, if colAt lam i = j.val then 1 else 0 := by
  rw [conjugate_row, colLen_eq_card, col, Finset.card_filter]
  rw [← Finset.sum_attach]
  exact (Equiv.sum_comp (reading lam) (fun u => if u.val.2 = j.val then 1 else 0)).symm

end LeanSF.QtKostka
