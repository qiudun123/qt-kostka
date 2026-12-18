module

public import Papers.QtKostka.PlacementLists
import Mathlib.Tactic.FinCases

/-!
# Checking refinements of words of length four

Reduce completeness to four independent, bounded coordinates.
No enumeration of functions or permutations is needed in the kernel.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- The elementary injectivity criterion at four distinct positions. -/
theorem injective_four (g : Fin 4 → Fin 4) :
    Function.Injective g ↔
      g 0 ≠ g 1 ∧ g 0 ≠ g 2 ∧ g 0 ≠ g 3 ∧ g 1 ≠ g 2 ∧ g 1 ≠ g 3 ∧ g 2 ≠ g 3 := by
  constructor
  · intro h
    exact ⟨h.ne (by decide),h.ne (by decide),h.ne (by decide),
      h.ne (by decide),h.ne (by decide),h.ne (by decide)⟩
  · rintro ⟨a,b,c,d,e,f⟩ i j he
    fin_cases i <;> fin_cases j <;> simp_all

/-- Validate a proposed list using every possible choice of four values. -/
theorem checkRefinements_four (w : ContentWords 4 α) (s : List (Fin 4 → Fin 4))
    (hn : s.Nodup)
    (hm : ∀ g ∈ s, (∀ i j, g i = g j → i = j) ∧ ∀ i, g i ∈ labelBlock 4 α (w.val i))
    (hc : ∀ x ∈ labelBlock 4 α (w.val 0), ∀ y ∈ labelBlock 4 α (w.val 1),
      ∀ z ∈ labelBlock 4 α (w.val 2), ∀ t ∈ labelBlock 4 α (w.val 3),
        x ≠ y → x ≠ z → x ≠ t → y ≠ z → y ≠ t → z ≠ t → ![x,y,z,t] ∈ s) :
    ListsRefinements w s := by
  refine ⟨hn,fun g => ⟨fun h => ⟨fun i j => (hm g h).1 i j,(hm g h).2⟩,?_⟩⟩
  rintro ⟨hi,hg⟩
  obtain ⟨a,b,c,d,e,f⟩ := (injective_four g).mp hi
  have h := hc _ (hg 0) _ (hg 1) _ (hg 2) _ (hg 3) a b c d e f
  have he : ![g 0, g 1, g 2, g 3] = g := by funext i; fin_cases i <;> rfl
  rwa [he] at h

/-- Direct formula in the four entries for any color before cyclic reduction. -/
def squareResidue (z : Color 4) (p : Fin 4 → ℕ) : Color 4 :=
  colorOf 4 (z.val + (4*p 0 + 1*p 1 + 5*p 2 + 2*p 3))

/-- Exact reduction of the original placement-color formula. -/
theorem placementColor_square (z : Color 4) (p : Fin 4 → ℕ) :
    placementColor squareShape z p = squareResidue z p := by
  rw [placementColor, Fin.sum_univ_four, squareShape_labels, squareShape_labels,
    squareShape_labels, squareShape_labels]
  rfl

/-- The period and the shift for all rows and columns of the example. -/
theorem square_color_parameters : colorModulus 4 = 9 ∧ colorBlock 4 = 3 := by decide

end LeanSF.QtKostka
