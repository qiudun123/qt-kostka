module

public import Papers.QtKostka.SignedRank

/-!
# The ordinary specialization of the cut expansion

Zero out the negative letters. The equality with the filling sum
now follows from the proved comparison of standardizations, including
the inversion, descent and arm statistics of the original word.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField FundamentalWords FundamentalPolynomials
open SignedAlphabet FundamentalShuffle FundamentalSymmetricCompatibility
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {A : Type}

/-- Compare the polynomial weight with the one on the standardized word. -/
theorem fillingWeight_standardize (μ : Nat.Partition n) (w : Fin n → Fin k) :
    fillingWeight q t μ (standardize w) = fillingWeight q t μ w := by
  rw [fillingWeight_eq, fillingWeight_eq, fillingDegree_standardize, descents_standardize]

/-- Positive weights recover the ordinary fundamental realization. -/
theorem positiveRealize (k n : ℕ) (c : Cuts n → RationalFunction) :
    orderedRealize (positiveWeight RationalFunction (α := Fin k)) n c = ordinaryRealize k n c := by
  change (∑ S, c S • weightedFundamental (positiveWeight RationalFunction (α := Fin k)) n S) = _
  simp only [weightedFundamental_positive, ordinaryRealize_apply]

/-- Actual cut expansion of the sum over ordinary fillings. -/
theorem ordinaryRealize_fillingCuts (μ : Nat.Partition n) (k : ℕ) :
    ordinaryRealize k n (fillingCuts μ) = readAlphabet k (fillingFunction q t μ).val := by
  let _ := SignedAlphabet.fintype (Fin k)
  rw [← positiveRealize, orderedRealize_fillingCuts]
  change _ = (specialize RationalFunction k (fillingFunction q t μ).val).val
  rw [specialize_fillingFunction, fillingPolynomial]
  let emb : (Fin n → Fin k) → (Fin n → Letter (Fin k)) := fun w => positive ∘ w
  have hi : Function.Injective emb :=
    fun _ _ h => funext fun j => congrArg value (congrFun h j)
  symm
  apply Fintype.sum_of_injective emb hi
  · intro w hw
    have hn : ∃ j, IsNegative (w j) := by
      by_contra! h
      apply hw
      refine ⟨value ∘ w, funext fun j => ?_⟩
      change toLex ((ofLex (w j)).1, true) = w j
      have hh : (ofLex (w j)).2 = true := Bool.eq_true_of_not_eq_false (h j)
      rw [← hh]
      exact toLex_ofLex _
    obtain ⟨j,hj⟩ := hn
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [positiveWeight, hj]), smul_zero]
  · intro w
    unfold emb
    rw [signedRank_positive, fillingWeight_standardize]
    simp [positiveWeight, positive, IsNegative, value]

end LeanSF.QtKostka
