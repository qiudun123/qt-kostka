module

public import Papers.QtKostka.CodeBijection

/-!
# The degree moment over all words of a fixed content

Swapping the second position with its actual comparison position
preserves the content and leaves the first letter alone. This turns the
sum of the diagram-dependent degrees into a sum of ordinary inversions.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ}

/-- A position permutation preserves every multiplicity. -/
theorem HasContent.reindex {w : Fin n → Fin k} (h : HasContent α w) (σ : Equiv.Perm (Fin n)) :
    HasContent α (w ∘ σ) := by
  intro a
  rw [← h a, Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp σ (fun i => if w i = a then 1 else 0)

/-- The transposition acting on positions of words of fixed content. -/
def swapPositions (α : Fin k → ℕ) (i j : Fin n) : Equiv.Perm (ContentWords n α) where
  toFun w := ⟨w.val ∘ Equiv.swap i j, w.property.reindex _⟩
  invFun w := ⟨w.val ∘ Equiv.swap i j, w.property.reindex _⟩
  left_inv w := Subtype.ext (funext fun a => congrArg w.val (Equiv.swap_apply_self i j a))
  right_inv w := Subtype.ext (funext fun a => congrArg w.val (Equiv.swap_apply_self i j a))

/-- Pointwise form for a transposition of positions. -/
theorem swapPositions_apply (i j : Fin n) (w : ContentWords n α) (a : Fin n) :
    (swapPositions α i j w).val a = w.val (Equiv.swap i j a) := rfl

/-- Number of strict wins at an ordered pair of positions. -/
noncomputable def wins (α : Fin k → ℕ) (i j : Fin n) : ℕ :=
  ∑ w : ContentWords n α, if w.val j < w.val i then 1 else 0

/-- First reindexing in the moment calculation, with the true comparison index. -/
theorem wins_comparison (μ : Nat.Partition n) (α : Fin k → ℕ)
    {i j : Fin n} (hij : i < j) : wins α i (comparisonIndex μ i j) = wins α i j := by
  unfold wins
  apply Fintype.sum_equiv (swapPositions α j (comparisonIndex μ i j))
  intro w
  rw [swapPositions_apply, swapPositions_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hij.ne (lt_comparisonIndex μ hij).ne]

/-- A second position swap interchanges strict wins with strict losses. -/
theorem wins_symm (α : Fin k → ℕ) (i j : Fin n) : wins α i j = wins α j i := by
  unfold wins
  apply Fintype.sum_equiv (swapPositions α i j)
  intro w
  rw [swapPositions_apply, swapPositions_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- The two strict comparisons together count unequal letters. -/
theorem twice_wins (α : Fin k → ℕ) (i j : Fin n) :
    2 * wins α i j = ∑ w : ContentWords n α, if w.val i ≠ w.val j then 1 else 0 := by
  rw [two_mul]
  have h : wins α i j + wins α i j = wins α i j + wins α j i :=
    congrArg (wins α i j + ·) (wins_symm α i j)
  rw [h, wins, wins, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> omega

/-- Summing (9) over all words gives the sum of the ordinary inversion numbers. -/
theorem sum_degree_eq_ordinary (μ : Nat.Partition n) (α : Fin k → ℕ) :
    (∑ w : ContentWords n α, fillingDegree μ w.val) =
      ∑ w : ContentWords n α, ordinaryInversions w.val := by
  simp only [fillingDegree_eq_card, degreePairs, ordinaryInversions, Finset.card_filter]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  exact wins_comparison μ α (Finset.mem_filter.mp hp).2

/-- Equality of the first moments of the two bounded families in (53). -/
theorem sum_degree_eq_weights (μ : Nat.Partition n) (hα : IsWeakComposition n α) :
    (∑ w : ContentWords n α, fillingDegree μ w.val) =
      ∑ e : Admissible n α, admissibleWeight e := by
  rw [sum_degree_eq_ordinary]
  exact Fintype.sum_equiv (contentCodeEquiv hα) _ _ fun w => (contentCode_weight w).symm

end LeanSF.QtKostka
