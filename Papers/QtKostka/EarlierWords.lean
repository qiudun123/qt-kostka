module

public import Papers.QtKostka.EarlierPrefix
public import Papers.QtKostka.SegmentChange

/-!
# Earlier fillings are represented by earlier words

Use the same offsets in every comparison with a fixed filling T. If the
descent set changes, the new runs cut every edge after the first difference.
Otherwise the old segments can be kept.
-/

@[expose] public section

namespace LeanSF.QtKostka

/-- Lemma A.10 for the full order on all standard fillings and the same
specialization and key offsets as in Definition A.7. -/
def EarlierWords : Prop :=
  ∀ {n : ℕ} (μ : Nat.Partition n) (T S : StandardWord n), fillingKey μ S < fillingKey μ T →
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    ∃ v : Fin n → Fin n,
      WordBefore (width μ) (segmentOffsets μ (descents μ T)) v (fillingWord μ T) ∧
      ∀ a, segmentEval μ (wordValue (tau n) v a) = coordinates μ S a

/-- The explicit run construction handles both kinds of earlier fillings. -/
theorem earlierWords : EarlierWords := by
  intro n μ T S h
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  rcases (fillingKey_lt_iff μ S T).mp h with hd | ⟨he, hp⟩
  · obtain ⟨i, hi, hn, hm⟩ := descentKey_lt_iff.mp hd
    have hs := subset_replacementCuts hi hn
    exact ⟨segmentWord μ (replacementCuts (descents μ T) i) S,
      replacement_word_before hm hs, segmentEval_wordValue hs⟩
  · have hs : descents μ S ⊆ descents μ T := he.subset
    exact ⟨segmentWord μ (descents μ T) S, earlier_segmentWord hs (Finset.Subset.refl _) hp,
      segmentEval_wordValue hs⟩

end LeanSF.QtKostka
