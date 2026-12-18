module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

/-! Actual counts of cells left of and below a cell in the French drawing of a Young diagram. -/

@[expose] public section

namespace LeanSF

def diagramLeftCells (D : YoungDiagram) (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  D.cells.filter (fun b => b.1 = c.1 ∧ b.2 < c.2)

def diagramBelowCells (D : YoungDiagram) (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  D.cells.filter (fun b => b.1 < c.1 ∧ b.2 = c.2)

theorem diagramLeftCells_eq (D : YoungDiagram) {c : ℕ × ℕ} (hc : c ∈ D) :
    diagramLeftCells D c = {c.1} ×ˢ Finset.range c.2 := by
  ext b
  simp only [diagramLeftCells, Finset.mem_filter, YoungDiagram.mem_cells,
    Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    exact D.up_left_mem (by omega) (by omega) hc

theorem diagramBelowCells_eq (D : YoungDiagram) {c : ℕ × ℕ} (hc : c ∈ D) :
    diagramBelowCells D c = Finset.range c.1 ×ˢ {c.2} := by
  ext b
  simp only [diagramBelowCells, Finset.mem_filter, YoungDiagram.mem_cells,
    Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    exact D.up_left_mem (by omega) (by omega) hc

def diagramCoarm (D : YoungDiagram) (c : ℕ × ℕ) : ℕ := (diagramLeftCells D c).card

def diagramColeg (D : YoungDiagram) (c : ℕ × ℕ) : ℕ := (diagramBelowCells D c).card

theorem diagramCoarm_eq_column (D : YoungDiagram) {c : ℕ × ℕ} (hc : c ∈ D) :
    diagramCoarm D c = c.2 := by
  rw [diagramCoarm, diagramLeftCells_eq D hc]
  simp

theorem diagramColeg_eq_row (D : YoungDiagram) {c : ℕ × ℕ} (hc : c ∈ D) :
    diagramColeg D c = c.1 := by
  rw [diagramColeg, diagramBelowCells_eq D hc]
  simp

theorem partitionDiagram_injective (n : ℕ) :
    Function.Injective (YoungDiagram.ofPartition (n := n)) := by
  intro μ ν h
  apply Nat.Partition.ext
  have hh := congrArg (fun D : YoungDiagram => (D.rowLens : Multiset ℕ)) h
  simpa only [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq] using hh

theorem diagramOrigin_mem_iff (D : YoungDiagram) : (0, 0) ∈ D ↔ 0 < D.card := by
  constructor
  · intro h
    exact Finset.card_pos.mpr ⟨(0, 0), h⟩
  · intro h
    obtain ⟨c, hc⟩ := Finset.card_pos.mp h
    exact D.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) hc

end LeanSF
