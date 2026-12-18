module

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

/-! Actual Young-diagram row and column prefixes obey a rectangle bound, with equality at the critical column height. -/

@[expose] public section

namespace LeanSF

theorem card_filter_lt_eq_sum_fibers {σ : Type*} [DecidableEq σ]
    (s : Finset σ) (f : σ → ℕ) (k : ℕ) :
    (s.filter (fun c => f c < k)).card =
      ∑ i ∈ Finset.range k, (s.filter (fun c => f c = i)).card := by
  have hf : (s.filter (fun c => f c < k) : Set σ).MapsTo f (Finset.range k) := by
    intro c hc
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hc).2
  rw [Finset.card_eq_sum_card_fiberwise hf]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  ext c
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hc, _⟩, hci⟩
    exact ⟨hc, hci⟩
  · rintro ⟨hc, hci⟩
    refine ⟨⟨hc, ?_⟩, hci⟩
    rw [hci]
    exact Finset.mem_range.mp hi

theorem diagramRowPrefix_card (D : YoungDiagram) (k : ℕ) :
    (D.cells.filter (fun c => c.1 < k)).card = ∑ i ∈ Finset.range k, D.rowLen i := by
  rw [card_filter_lt_eq_sum_fibers]
  apply Finset.sum_congr rfl
  intro i _
  exact (D.rowLen_eq_card (i := i)).symm

theorem diagramColPrefix_card (D : YoungDiagram) (l : ℕ) :
    (D.cells.filter (fun c => c.2 < l)).card = ∑ j ∈ Finset.range l, D.colLen j := by
  rw [card_filter_lt_eq_sum_fibers]
  apply Finset.sum_congr rfl
  intro j _
  exact (D.colLen_eq_card (j := j)).symm

theorem diagram_prefix_rectangle_le (D : YoungDiagram) (k l : ℕ) :
    (D.cells.filter (fun c => c.1 < k)).card +
      (D.cells.filter (fun c => c.2 < l)).card ≤ D.card + k * l := by
  let R := D.cells.filter (fun c => c.1 < k)
  let C := D.cells.filter (fun c => c.2 < l)
  have hU : (R ∪ C).card ≤ D.card := by
    apply Finset.card_le_card
    intro c hc
    rcases Finset.mem_union.mp hc with hr | hc
    · exact (Finset.mem_filter.mp hr).1
    · exact (Finset.mem_filter.mp hc).1
  have hI : (R ∩ C).card ≤ k * l := by
    have hs : R ∩ C ⊆ Finset.range k ×ˢ Finset.range l := by
      intro c hc
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_inter.mp hc).1).2,
          Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_inter.mp hc).2).2⟩
    simpa only [Finset.card_product, Finset.card_range] using Finset.card_le_card hs
  have he := Finset.card_union_add_card_inter R C
  change R.card + C.card ≤ D.card + k * l
  omega

theorem diagram_prefix_rectangle_eq (D : YoungDiagram) (l : ℕ) :
    (D.cells.filter (fun c => c.1 < D.colLen l)).card +
      (D.cells.filter (fun c => c.2 < l)).card = D.card + D.colLen l * l := by
  let R := D.cells.filter (fun c => c.1 < D.colLen l)
  let C := D.cells.filter (fun c => c.2 < l)
  have hU : R ∪ C = D.cells := by
    ext c
    constructor
    · intro hc
      rcases Finset.mem_union.mp hc with hr | hc
      · exact (Finset.mem_filter.mp hr).1
      · exact (Finset.mem_filter.mp hc).1
    · intro hc
      by_cases hr : c.1 < D.colLen l
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, hr⟩)
      · apply Finset.mem_union_right
        apply Finset.mem_filter.mpr
        refine ⟨hc, ?_⟩
        by_contra hj
        have hm : (c.1, l) ∈ D := D.up_left_mem le_rfl (Nat.le_of_not_gt hj) hc
        exact hr (YoungDiagram.mem_iff_lt_colLen.mp hm)
  have hI : R ∩ C = Finset.range (D.colLen l) ×ˢ Finset.range l := by
    ext c
    simp only [R, C, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hi⟩, ⟨_, hj⟩⟩
      exact ⟨hi, hj⟩
    · rintro ⟨hi, hj⟩
      have hm : (c.1, l) ∈ D := YoungDiagram.mem_iff_lt_colLen.mpr hi
      have hc : c ∈ D := D.up_left_mem le_rfl (Nat.le_of_lt hj) hm
      exact ⟨⟨hc, hi⟩, ⟨hc, hj⟩⟩
  have he := Finset.card_union_add_card_inter R C
  rw [hU, hI, Finset.card_product, Finset.card_range, Finset.card_range] at he
  exact he.symm

end LeanSF
