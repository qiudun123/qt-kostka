module

public import Papers.QtKostka.KeptPairs
import Mathlib.Tactic.FinCases

/-!
# The six residues on the output word

A placement on the three ones of 2111 uses precisely the labels
1, 2 and 5. The column color is added after computing the six
unshifted residues.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The labels on the three occurrences of 1 in 2111. -/
theorem hook_one_labels :
    ((Finset.univ.filter fun i => ((hookOutput 0).val i).val = 0).image
      (fun i => boxLabel (reading squareShape i))) = {1,2,5} := by
  simp only [hookOutput_val, squareShape_labels]
  decide

/-- The six possible residues before adding the color. -/
def hookSix : List ℕ := [0,2,3,4,5,7]

/-- The set of residues as a function of the two different labels. -/
theorem hookSix_image :
    let s : Finset ℕ := {1,2,5}
    (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => (2*p.1 + p.2) % 9) =
      hookSix.toFinset := by decide

/-- Test for a hit in color zero, directly on unshifted residues. -/
def hookSelects (s x : ℕ) : Bool :=
  decide ((s+x) % 9 = 0 ∨ (s+x) % 9 = 6)

/-- Both allowed residues b for a hit in row color zero. -/
theorem hookSelects_hit (s x : ℕ) :
    colorHit (zeroColor 4) (colorOf 4 (s+x)) = if hookSelects s x then 1 else 0 := by
  have h : ∀ b : Color 4, colorHit (zeroColor 4) b =
      if b.val = 0 ∨ b.val = 6 then 1 else 0 := by decide
  simp only [h, hookSelects, decide_eq_true_eq, colorOf, square_color_parameters.1]

/-- The selected residues in the three cases of Example 2.8. -/
theorem hookSix_selected :
    hookSix.filter (hookSelects 1) = [5] ∧ hookSix.filter (hookSelects 2) = [4,7] ∧
    hookSix.filter (hookSelects 3) = [3] := by decide

/-- Six colors, including the starting color of the term. -/
def hookSixColors (z : Color 4) : List (Color 4) :=
  hookSix.map fun x => colorOf 4 (z.val + x)

/-- Each surviving sequence in the two columns gives the same six residues up to color shift. -/
theorem keptPairs_six (j : Fin 4) (p : ColoredTerm 4) (hp : p ∈ keptPairs j) :
    (hookOutputMaps.map (fun g => squareResidue p.2 (p.1 ∘ g))).Perm (hookSixColors p.2) := by
  fin_cases j <;> simp [keptPairs, kept0210, kept1200] at hp
  all_goals repeat' rcases hp with rfl | hp
  all_goals decide

end LeanSF.QtKostka
