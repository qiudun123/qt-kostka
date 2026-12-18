module

public import Papers.QtKostka.SegmentDegree

/-!
# Degree and nonvanishing of the specialized diagonal

Every factor of the word diagonal specializes to the difference between
the value at the current cell and the value at a strictly earlier cell.
The original column labels and the actual order of τ separate these values.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial

section Specialize

variable {n : ℕ} [Fact (Irreducible (colorPolynomial n))]
  {μ : Nat.Partition n} {T : StandardWord n} {j k : Fin n}

/-- The possible value indexed by a smaller key specializes to an earlier cell value. -/
theorem smallerAt_specialization (h : k ∈ smallerAt μ T j) :
    ∃ q < j, segmentEval μ (nextValue (tau n) (countsAt μ T j) k) = readingValues μ q := by
  obtain ⟨e, he, rfl⟩ := smallerAt_degreePair h
  obtain ⟨q, hq, _, hlabel⟩ := degreePair_matchesNext he
  refine ⟨q, hq, ?_⟩
  rw [segmentEval_nextValue, hlabel]
  rfl

/-- Each diagonal difference specializes to a nonzero scalar. -/
theorem fillingWord_factor_ne_zero (h : k ∈ smallerAt μ T j) :
    segmentEval μ (wordValue (tau n) (fillingWord μ T) (T j) -
      nextValue (tau n) (countsAt μ T j) k) ≠ 0 := by
  obtain ⟨q, hq, he⟩ := smallerAt_specialization h
  rw [map_sub, he, fillingWord, segmentEval_at_entry (Finset.Subset.refl _)]
  exact sub_ne_zero.mpr ((readingValues_injective μ).ne hq.ne.symm)

/-- In particular specialization cannot annihilate the whole product. -/
theorem fillingWord_delta_ne_zero (μ : Nat.Partition n) (T : StandardWord n) :
    segmentEval μ (wordDelta (width μ) (segmentOffsets μ (descents μ T)) (tau n)
      (fillingWord μ T)) ≠ 0 := by
  rw [wordDelta, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
  obtain ⟨j, rfl⟩ := T.surjective a
  rw [wordBlock, map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  rw [fillingWord, segmentWord_apply] at hk
  exact fillingWord_factor_ne_zero hk

end Specialize

/-- Lemma A.9 at full length with the offsets determined by the actual segment tops. -/
def WordDegreeLemma : Prop :=
  ∀ {n : ℕ} (μ : Nat.Partition n) (T : StandardWord n),
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    let Δ := wordDelta (width μ) (segmentOffsets μ (descents μ T)) (tau n) (fillingWord μ T)
    Δ.totalDegree = fillingDegree μ T ∧ segmentEval μ Δ ≠ 0

/-- The exact degree of Δ and its nonvanishing after specialization. -/
theorem wordDegreeLemma : WordDegreeLemma := by
  intro n μ T
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have ht : tau n ≠ 0 := (tau_isPrimitiveRoot n).ne_zero (Nat.ne_zero_of_lt (twice_lt_colorModulus n))
  exact ⟨(wordDelta_degree ht _ _ _).trans (fillingWord_degree μ T), fillingWord_delta_ne_zero μ T⟩

end LeanSF.QtKostka
