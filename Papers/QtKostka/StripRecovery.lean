module

public import Papers.QtKostka.StripContent

/-!
# Recovering the inner tableau

Column strictness places the lower neighbor of each upper cell in
the old diagram. Restriction to that diagram recovers smaller letters
whose horizontal extension is the original reading word.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {m k : ℕ} {μ : Nat.Partition m} {w : Fin n → Fin (k+1)}

/-- The largest entries form a horizontal strip. -/
theorem remainingCells_strip (hw : SemistandardWord lam w)
    (he : remainingCells lam w = (ofPartition μ).cells) : HorizontalStrip μ lam := by
  apply strip_cells_iff.mpr
  constructor
  · exact cells_subset_iff.mp (he ▸ remainingCells_subset lam w)
  intro i j hp
  obtain ⟨a,ha⟩ := exists_boxAt ((ofPartition lam).up_left_mem
    (Nat.le_succ i) le_rfl hp)
  obtain ⟨b,hb⟩ := exists_boxAt hp
  have hr : rowAt lam a < rowAt lam b := by
    change (boxAt lam a).1 < (boxAt lam b).1
    rw [ha,hb]
    exact Nat.lt_succ_self _
  have hc : colAt lam a = colAt lam b := by
    change (boxAt lam a).2 = (boxAt lam b).2
    rw [ha,hb]
  have hl := (hw.2 hr hc).trans_le (Fin.le_last _)
  rw [← mem_cells, ← he, ← ha, mem_remainingCells]
  exact hl.ne

/-- The remaining shape determines a restriction of the word whose extension is w. -/
theorem stripWord_exists (h : HorizontalStrip μ lam)
    (he : remainingCells lam w = (ofPartition μ).cells) :
    ∃ u : Fin m → Fin k, stripWord h u = w := by
  have hn (j : Fin n) : boxAt lam j ∈ ofPartition μ ↔ w j ≠ Fin.last k := by
    rw [← mem_cells, ← he, mem_remainingCells]
  have ha (i : Fin m) : w (stripIndex h i) < Fin.last k :=
    lt_of_le_of_ne (Fin.le_last _) ((hn _).mp
      ((stripIndex_exists h _).mpr ⟨i,rfl⟩))
  let u : Fin m → Fin k := fun i => ⟨(w (stripIndex h i)).val,ha i⟩
  refine ⟨u,?_⟩
  funext j
  by_cases hj : boxAt lam j ∈ ofPartition μ
  · obtain ⟨i,rfl⟩ := (stripIndex_exists h j).mp hj
    rw [stripWord_inside]
    rfl
  rw [stripWord_outside h u hj]
  exact (of_not_not (mt (hn j).mpr hj)).symm

/-- The shape of the old positions and all their values are determined uniquely. -/
theorem stripWord_shape {ν : Nat.Partition m} {u v : Fin m → Fin k}
    {h : HorizontalStrip μ lam} {g : HorizontalStrip ν lam}
    (he : stripWord h u = stripWord g v) : μ = ν := by
  apply (equivPartition (n := m)).symm.injective
  apply Subtype.ext
  apply YoungDiagram.ext
  change (ofPartition μ).cells = (ofPartition ν).cells
  rw [← stripWord_remaining h u, ← stripWord_remaining g v, he]

/-- For a fixed shape the extension is injective. -/
theorem stripWord_injective (h : HorizontalStrip μ lam) :
    Function.Injective (stripWord (k := k) h) := by
  intro u v he
  funext i
  exact Fin.castSucc_injective k (by rw [← stripWord_inside h u, ← stripWord_inside h v, he])

end LeanSF.QtKostka
