module

public import Papers.QtKostka.ExchangeIteration

/-!
# Output values on the full set of refinements

The placement and discard identity can now be used after applying all
the exchanges. For output words with higher descent sets every one of
the relevant refinements has higher descent set as well.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {lam μ : Nat.Partition n} {D : Finset (Fin n)}
  {S : Finset (TableColumn lam)}

/-- Formula (87) for just one column, after the full procedure and discard. -/
theorem columnOutput_sum (μ : Nat.Partition n) (w : OutputWord lam) (C : TableColumn lam) :
    residueValue (tableResidues μ (.inl w) C) =
      ∑ T ∈ allRefinements w, termValue μ (columnTerms C) T :=
  outputResidues_flatMap μ w (columnTerms C)

/-- Formula (87) for any subset of columns and any output word. -/
theorem lineValue_output (μ : Nat.Partition n) (S : Finset (TableColumn lam))
    (w : OutputWord lam) :
    lineValue μ S (.inl w) =
      ∑ T ∈ allRefinements w, (lowerValues μ S T +
        oppositeProduct (fillingOperator μ true) (sortingSteps lam) (upperValues μ S) T) := by
  rw [lineValue_sum]
  simp only [columnOutput_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.sum_apply, sum_columnTerms, Pi.add_apply]

/-- A larger descent set on a word forces one on each of its refinements. -/
theorem refinement_above {k : ℕ} {α : Fin k → ℕ} {w : ContentWords n α}
    (hw : descentKey D < descentKey (descents μ w.val)) {T : StandardWord n}
    (ht : T ∈ allRefinements w) : descentKey D < descentKey (descents μ T) :=
  hw.trans_le (descentKey_mono (refinement_descents μ (mem_allRefinements.mp ht)).1)

/-- Lemma 5.11(2), including column sets of arbitrary costs. -/
theorem lineValue_output_zero (h : HigherFlags μ D S) (w : OutputWord lam)
    (hw : descentKey D < descentKey (descents μ w.val)) : lineValue μ S (.inl w) = 0 := by
  rw [lineValue_output]
  obtain ⟨hf,hg⟩ := flagValues_lift h
  apply Finset.sum_eq_zero
  intro T ht
  have hd := refinement_above hw ht
  rw [hf.1 T hd, (hg.opposite (sortingSteps lam)).1 T hd, add_zero]

/-- The full output vector on the required descent fiber, by its placement sums. -/
noncomputable def outputValues (μ : Nat.Partition n) (D : Finset (Fin n))
    (S : Finset (TableColumn lam)) (w : ContentFiber μ (partitionRow lam) D) :
    ColorField n :=
  lineValue μ S (.inl w.val)

end LeanSF.QtKostka
