module

public import Papers.QtKostka.WordDifferences

/-!
# The span over a fixed prefix and the letterwise test

The initial and target lists agree whenever the prefixes have the
same content. Group the test function by the letter that contributed
each term.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial Submodule

variable {n : ℕ} {lam : Nat.Partition n} {b L : ℕ} {y : Fin n → ℤ} {K : Type*} [Field K]

/-- The two orders induce the same comparison for a common prefix content. -/
theorem same_content_order (hL : 0 < L) {u v : Fin b → Fin n} (he : wordContent u = wordContent v)
    (i j : Fin n) :
    firstWordKey L y (snocWord u i) < firstWordKey L y (snocWord v j) ↔
      WordBefore L y (snocWord u i) (snocWord v j) := by
  have hn : ¬ContentBefore L y (wordContent u) (wordContent u) := fun h => h.ne rfl
  rw [firstWordKey_lt_snoc hL,wordBefore_snoc,← he,append_before_iff hL,
    (appendContent_injective _).eq_iff,or_iff_right hn,and_iff_right rfl]

/-- The span equality at the end of the first-basis proof, for one fixed prefix. -/
theorem extension_span_at (L : ℕ) (y : Fin n → ℤ) (t : K)
    (F : (Fin b → Fin n) → WordFn n b K) (u : Fin b → Fin n) :
    span (MvPolynomial (Fin n) K) (Set.range fun i =>
      firstExtension L y t F (snocWord u i)) =
    span (MvPolynomial (Fin n) K) (Set.range fun a : Fin n =>
      prefixPull n b K (F u) * wordCoord n t (Fin.last b) ^ a.val) := by
  simp only [firstExtension_snoc]
  exact blockPolynomial_span L y t (wordContent u) (prefixPull n b K (F u))
    (wordCoord n t (Fin.last b))

/-- All occurrences of an individual letter contribute a geometric sum. -/
theorem word_letter_sum (t : K) (v : Fin b → Fin n) (k : Fin n) :
    (∑ a, if v a = k then wordValue t v a else 0) =
      C (∑ c ∈ Finset.range (wordContent v k), t^c) * X k := by
  induction b with
  | zero => simp [wordContent, prefixContent_zero]
  | succ b ih =>
    induction v using snocWord_cases with
    | h u i =>
      rw [Fin.sum_univ_castSucc,wordValue_last,snocWord_last,wordContent_snoc]
      simp only [snocWord_castSucc,wordValue_castSucc,ih]
      by_cases h : k = i
      · subst i
        simp only [appendContent,ite_true,Finset.sum_range_succ,map_add,add_mul,nextValue]
      · simp [appendContent,h,Ne.symm h]

/-- The contribution of one letter to the first test, including a missing letter. -/
theorem word_letter_test (t : K) (v : Fin b → Fin n) (k : Fin n) :
    C (t - 1) * (∑ a, if v a = k then wordValue t v a else 0) =
      C (t ^ wordContent v k - 1) * X k := by
  rw [word_letter_sum, ← mul_assoc, ← map_mul, mul_comm (t - 1), geom_sum_mul]


end LeanSF.QtKostka
