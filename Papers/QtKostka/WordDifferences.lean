module

public import Papers.QtKostka.Interchange

/-!
# Two functions detecting a reversal of word order

The sum of the values in the prefix telescopes letter by letter when
multiplied by t-1. Its change and that of the last coordinate are exactly
the two differences from the append lemma.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial

variable {n b : ℕ} {K : Type*} [Field K]

/-- Appending the next value increases the sum of the prospective roots
by exactly t-1 times this new value. -/
theorem sum_nextValue_append (t : K) (γ : Fin n → ℕ) (i : Fin n) :
    (∑ k, nextValue t (appendContent γ i) k) - (∑ k, nextValue t γ k) =
      C (t - 1) * nextValue t γ i := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [nextValue_append_self, map_sub, map_one, sub_mul, one_mul]
  · intro k _ hki
    simp only [nextValue, appendContent, ite_eq_right hki, sub_self]

/-- The telescoping identity over arbitrary prefix words, including the empty word. -/
theorem sum_wordValue (t : K) (v : Fin b → Fin n) :
    C (t - 1) * (∑ a, wordValue t v a) =
      (∑ k, nextValue t (wordContent v) k) - (∑ k, nextValue t (0 : Fin n → ℕ) k) := by
  induction b with
  | zero => simp [wordContent, prefixContent_zero]
  | succ b ih =>
    induction v using snocWord_cases with
    | h u i =>
      rw [Fin.sum_univ_castSucc, wordValue_last, wordContent_snoc]
      simp only [wordValue_castSucc]
      rw [mul_add, ih, ← sum_nextValue_append, add_comm, sub_add_sub_cancel]

/-- First test function from Lemma A.6. -/
noncomputable def prefixTest (n b : ℕ) (t : K) : WordFn n (b+1) K :=
  (fun _ => C (t - 1)) * ∑ a : Fin b, wordCoord n t a.castSucc

/-- This test uses only coordinate functions and a ground coefficient. -/
theorem prefixTest_mem (n b : ℕ) (t : K) : prefixTest n b t ∈ wordAlgebra n (b+1) t :=
  mul_mem (wordConst_mem _ _ _) (sum_mem fun _ _ => wordCoord_mem _ _ _)

/-- The first test is a difference of sums of roots, independent of the last letter. -/
theorem prefixTest_snoc (t : K) (v : Fin b → Fin n) (i : Fin n) :
    prefixTest n b t (snocWord v i) =
      (∑ k, nextValue t (wordContent v) k) - (∑ k, nextValue t (0 : Fin n → ℕ) k) := by
  rw [prefixTest, Pi.mul_apply, Finset.sum_apply]
  simpa only [wordCoord, wordValue_castSucc] using sum_wordValue t v

/-- The first difference is the form λ₁ of Lemma A.3. -/
theorem prefixTest_sub (t : K) (u v : Fin b → Fin n) (i j : Fin n) :
    prefixTest n b t (snocWord v j) - prefixTest n b t (snocWord u i) =
      prefixDifference t (wordContent u) (wordContent v) := by
  rw [prefixTest_snoc, prefixTest_snoc, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  simp only [prefixDifference, nextValue, map_sub, sub_mul]

/-- The last-coordinate difference is the form λ₂ of Lemma A.3. -/
theorem lastCoord_sub (t : K) (u v : Fin b → Fin n) (i j : Fin n) :
    wordCoord n t (Fin.last b) (snocWord v j) - wordCoord n t (Fin.last b) (snocWord u i) =
      appendDifference t (wordContent u) (wordContent v) i j := by
  rw [wordCoord, wordCoord, wordValue_last, wordValue_last]
  rfl

/-- Every reversal between the two manuscript orders has coprime test differences. -/
theorem reversed_coprime (μ : Nat.Partition n) (y : Fin n → ℤ) (hb : b + 1 ≤ n)
    {v w : Fin (b+1) → Fin n} (h : firstWordKey (width μ) y v < firstWordKey (width μ) y w)
    (hr : wordOrderKey (width μ) y w < wordOrderKey (width μ) y v) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    CoprimeDifferences (tau n) v w := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have hL := width_pos μ (by omega)
  induction v using snocWord_cases with
  | h u i =>
    induction w using snocWord_cases with
    | h z j =>
      obtain ⟨ho, he⟩ := reversed_word_contents hL h ((wordBefore_iff_key_lt hL).mpr hr)
      have hu : (∑ k, wordContent u k) = b := sum_prefixContent u le_rfl
      have hz : (∑ k, wordContent z k) = b := sum_prefixContent z le_rfl
      have ha := appendLemma n μ y (wordContent u) (wordContent z) i j
        (hu.trans hz.symm) (hu.trans_lt hb) ho he
      refine ⟨prefixTest n b (tau n), wordCoord n (tau n) (Fin.last b),
        prefixTest_mem _ _ _, wordCoord_mem _ _ _, ?_⟩
      rw [prefixTest_sub, lastCoord_sub]
      exact ha.2.2.2.2.2.2

end LeanSF.QtKostka
