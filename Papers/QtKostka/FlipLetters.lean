module

public import Papers.QtKostka.LetterMatching

/-!
# Flipping the remaining positions

Swap adjacent letters on a prescribed set. The flip is its own
inverse and preserves the active set whenever it acts inside it.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {μ : Nat.Partition n} {i : Fin (k-1)} {p : Fin n} {w v : Fin n → Fin k} {F : Finset (Fin n)}

/-- The transposition on any prescribed set of positions. -/
def flipLetters (i : Fin (k-1)) (F : Finset (Fin n)) (w : Fin n → Fin k) (j : Fin n) : Fin k :=
  if j ∈ F then Equiv.swap (left i) (right i) (w j) else w j

/-- Positions outside the selected set are fixed pointwise. -/
theorem flipLetters_fixed {j : Fin n} (hj : j ∉ F) :
    flipLetters i F w j = w j := ite_eq_right hj

/-- Two consecutive flips on the same positions cancel. -/
theorem flipLetters_twice (i : Fin (k-1)) (F : Finset (Fin n)) (w : Fin n → Fin k) :
    flipLetters i F (flipLetters i F w) = w := by
  funext j
  by_cases hj : j ∈ F <;> simp [flipLetters,hj]

/-- Flipping inside the active prefix is a recoloring. -/
theorem flipLetters_recolors (h : F ⊆ activePrefix p i w) :
    Recolors p i w (flipLetters i F w) := by
  constructor
  · ext j
    by_cases hj : j ∈ F
    · have ha := h hj
      obtain ⟨hlt,he⟩ := mem_activePrefix.mp ha
      refine iff_of_true (mem_activePrefix.mpr ⟨hlt,?_⟩) ha
      rcases he with he | he <;> simp [flipLetters,hj,he]
    · rw [mem_activePrefix,mem_activePrefix,flipLetters_fixed hj]
  · exact fun _ hj => flipLetters_fixed (mt (@h _) hj)

/-- The count change is the sum of the changes at the selected positions. -/
theorem flipLetters_sum (i : Fin (k-1)) (F : Finset (Fin n)) (w : Fin n → Fin k)
    (f : Fin k → ℤ) :
    ∑ a, f (flipLetters i F w a) - ∑ a, f (w a) =
      ∑ a ∈ F, (f (Equiv.swap (left i) (right i) (w a)) - f (w a)) := by
  rw [← Finset.sum_sub_distrib]
  symm
  calc
    _ = ∑ a ∈ F, (f (flipLetters i F w a) - f (w a)) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [flipLetters,ite_eq_left ha]
    _ = _ := Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
      rw [flipLetters_fixed ha,sub_self]

end LeanSF.QtKostka
