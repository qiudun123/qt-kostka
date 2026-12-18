module

public import Papers.QtKostka.MaskExchange

/-!
# Checking a sequence of exchanges at one permutation

Each branch needs only the values at a permutation and its adjacent
transposition. Leaves evaluate the initial polynomial. The list of
proposed values is indexed as a binary tree starting at index one.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- Read the coordinates in label order, given the inverse word. -/
def inverseMasks (B : Fin n → ℕ) (g : Fin n → Fin n) (L : List (OrbitTerm n)) : ℕ :=
  xorList (L.map fun p => p.2 <<< (∑ j, B (g j) * p.1 j))

/-- Conversion between label order and reading order. -/
theorem inverseMasks_eq (B : Fin n → ℕ) (T : StandardWord n) (L : List (OrbitTerm n)) :
    inverseMasks B T.symm L = orbitMasks B T L := by
  rw [inverseMasks,orbitMasks]
  apply congrArg xorList
  apply List.map_congr_left
  intro p _
  rw [orbitMask]
  congr 1
  apply Fintype.sum_equiv T.symm
  intro j
  rw [T.apply_symm_apply]

/-- A proposed node value. Missing slots are zero and are checked in the same way. -/
def nodeMask (A : List ℕ) (j : ℕ) : ℕ := A[j]?.getD 0

/-- Verify every leaf and every multiplication by an opposite generator. -/
def checkNodes (B : Fin n → ℕ) (L : List (OrbitTerm n)) (A : List ℕ) :
    List (Fin (n-1)) → (Fin n → Fin n) → ℕ → Bool
  | [], g, j => bitReduce n 12 (inverseMasks B g L) == nodeMask A j
  | i :: r, g, j =>
      (bitReduce n 4 (exchangeMask (B (g (largeLetter i))) (B (g (smallLetter i)))
        (nodeMask A (2*j)) (nodeMask A (2*j+1)) (nodeMask A j)) == 0) &&
      (checkNodes B L A r g (2*j) &&
        checkNodes B L A r (g ∘ positionSwap i) (2*j+1))

/-- The switched inverse word is given by switching the two positions. -/
theorem inverse_adjacent (T : StandardWord n) (i : Fin (n-1)) :
    (⇑(adjacentWord i T).symm) = T.symm ∘ positionSwap i := rfl

/-- The root gives the value of the actual product at this standard word. -/
theorem checkNodes_sound {B : Fin n → ℕ} (hB : ∀ j, boxLabel (reading μ j) = B j)
    (L : List (OrbitTerm n)) (A : List ℕ) (r : List (Fin (n-1))) (T : StandardWord n)
    (j : ℕ) (hc : checkNodes B L A r T.symm j = true) :
    oppositeProduct (fillingOperator μ true) r (orbitList μ L) T = bitValue n (nodeMask A j) := by
  induction r generalizing T j with
  | nil =>
    rw [checkNodes,beq_iff_eq] at hc
    rw [← hc,bitReduce_value,inverseMasks_eq,orbitMasks_value B hB,oppositeProduct]
    rfl
  | cons i r ih =>
    rw [checkNodes,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
    rw [oppositeProduct, Module.End.mul_apply]
    refine fillingOperator_mask hB i T _ (T.apply_symm_apply _) (T.apply_symm_apply _)
      (ih T _ hc.2.1) (ih (adjacentWord i T) (2*j+1) hc.2.2) ?_
    rw [← bitReduce_value n 4,hc.1,bitValue_zero]

end LeanSF.QtKostka
