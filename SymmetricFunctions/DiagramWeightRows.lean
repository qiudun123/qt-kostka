module

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-! Parameter-independent Young-diagram weight sums, transpose symmetry and exact padded row formulas. -/

@[expose] public section

namespace LeanSF

noncomputable def diagramWeightSum (R : Type*) [CommSemiring R] (a b : R) (D : YoungDiagram) : R :=
  ∑ c ∈ D.cells, a ^ c.2 * b ^ c.1

theorem diagramWeightSum_transpose (R : Type*) [CommSemiring R] (a b : R) (D : YoungDiagram) :
    diagramWeightSum R a b D.transpose = diagramWeightSum R b a D := by
  simp only [diagramWeightSum, YoungDiagram.transpose, Equiv.finsetCongr_apply,
    Finset.sum_map, Equiv.toEmbedding_apply, Equiv.prodComm_apply]
  apply Finset.sum_congr rfl
  intro c _
  exact mul_comm _ _

theorem diagramWeightSum_rows (R : Type*) [CommSemiring R] (a b : R) (D : YoungDiagram)
    (N : ℕ) (hN : D.colLen 0 ≤ N) :
    diagramWeightSum R a b D = ∑ i ∈ Finset.range N,
      (∑ j ∈ Finset.range (D.rowLen i), a ^ j) * b ^ i := by
  have hf : ∀ c ∈ D.cells, c.1 ∈ Finset.range N := by
    intro c hc
    have hc0 : (c.1, 0) ∈ D := D.up_left_mem (le_refl _) (Nat.zero_le _) hc
    exact Finset.mem_range.mpr ((YoungDiagram.mem_iff_lt_colLen.mp hc0).trans_le hN)
  rw [diagramWeightSum, ← Finset.sum_fiberwise_of_maps_to hf (fun c => a ^ c.2 * b ^ c.1)]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ c ∈ D.row i, a ^ c.2 * b ^ c.1) = _
  rw [YoungDiagram.row_eq_prod]
  simp only [Finset.sum_product, Finset.sum_singleton]
  rw [← Finset.sum_mul]

theorem diagramWeightCandidate_rows (R : Type*) [CommRing R] (a b : R) (D : YoungDiagram)
    (N : ℕ) (hN : D.colLen 0 ≤ N) :
    1 - (1 - a) * (1 - b) * diagramWeightSum R a b D =
      b ^ N + (1 - b) * ∑ i ∈ Finset.range N, b ^ i * a ^ D.rowLen i := by
  have hm : (1 - a) * (1 - b) *
      (∑ i ∈ Finset.range N, (∑ j ∈ Finset.range (D.rowLen i), a ^ j) * b ^ i) =
      (1 - b) * ∑ i ∈ Finset.range N, b ^ i * (1 - a ^ D.rowLen i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    calc
      (1 - a) * (1 - b) * ((∑ j ∈ Finset.range (D.rowLen i), a ^ j) * b ^ i) =
          (1 - b) * b ^ i * ((∑ j ∈ Finset.range (D.rowLen i), a ^ j) * (1 - a)) := by ring
      _ = _ := by rw [geom_sum_mul_neg]; ring
  have hs : (∑ i ∈ Finset.range N, b ^ i * (1 - a ^ D.rowLen i)) =
      (∑ i ∈ Finset.range N, b ^ i) - ∑ i ∈ Finset.range N, b ^ i * a ^ D.rowLen i := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  have hg : (1 - b) * (∑ i ∈ Finset.range N, b ^ i) = 1 - b ^ N := by
    rw [mul_comm]
    exact geom_sum_mul_neg b N
  rw [diagramWeightSum_rows R a b D N hN, hm, hs, mul_sub, hg]
  ring

end LeanSF
