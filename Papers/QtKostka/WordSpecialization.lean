module

public import Papers.QtKostka.WordDegree
public import Papers.QtKostka.EarlierWords

/-!
# Keeping the x variables and specializing only the coefficients

An interpolant is jointly homogeneous before specialization. Replace the
z variables by their scalar values and retain each x variable. This
cannot raise degree, and evaluating afterwards commutes with substituting
the word coordinates before specialization.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial

variable {n b : ℕ} {K : Type*} [Field K]

/-- Replace the z variables by scalar values and retain the word variables. -/
noncomputable def specializeWord (z : Fin n → K) :
    MvPolynomial (Fin n ⊕ Fin b) K →ₐ[K] MvPolynomial (Fin b) K :=
  aeval (Sum.elim (fun i => C (z i)) X)

/-- Affine substitution in a joint representative does not raise total degree. -/
theorem specializeWord_degree (z : Fin n → K) (p : MvPolynomial (Fin n ⊕ Fin b) K) :
    (specializeWord z p).totalDegree ≤ p.totalDegree := by
  let g : Fin n ⊕ Fin b → MvPolynomial (Fin b) K := Sum.elim (fun i => C (z i)) X
  have hg (i) : (g i).totalDegree ≤ 1 := by
    cases i with
    | inl k => exact (totalDegree_C (z k)).le.trans (Nat.zero_le _)
    | inr a => exact (totalDegree_X a).le
  change (aeval g p).totalDegree ≤ _
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine le_trans ?_ (le_totalDegree hd)
  unfold Finsupp.prod Finsupp.sum
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hg i)).trans_eq (mul_one _))

/-- The degree bound for a jointly homogeneous representative, also if it is zero. -/
theorem specializeWord_homogeneous (z : Fin n → K) {p : MvPolynomial (Fin n ⊕ Fin b) K}
    {d : ℕ} (hp : p.IsHomogeneous d) : (specializeWord z p).totalDegree ≤ d := by
  by_cases h : p = 0
  · simp [h]
  · exact (specializeWord_degree z p).trans_eq (hp.totalDegree h)

/-- Evaluating the specialized representative equals specializing the value of
the original representative on any word giving the prescribed coordinates. -/
theorem specializeWord_eval (μ : Nat.Partition n) [Fact (Irreducible (colorPolynomial n))]
    (p : MvPolynomial (Fin n ⊕ Fin n) (ColorField n))
    (v : Fin n → Fin n) (S : StandardWord n)
    (hv : ∀ a, segmentEval μ (wordValue (tau n) v a) = coordinates μ S a) :
    eval (coordinates μ S) (specializeWord (readingValues μ) p) =
      segmentEval μ (jointWordEval (tau n) p v) := by
  rw [← aeval_eq_eval, specializeWord, jointWordEval, comp_aeval_apply, comp_aeval_apply]
  apply congrArg (fun g : Fin n ⊕ Fin n → ColorField n => aeval g p)
  funext i
  cases i with
  | inl k =>
    change aeval (coordinates μ S) (C (readingValues μ k)) = segmentEval μ (X k)
    rw [aeval_C, segmentEval_X]
    rfl
  | inr a =>
    change aeval (coordinates μ S) (X a) = segmentEval μ (wordValue (tau n) v a)
    rw [aeval_X, hv]

end LeanSF.QtKostka
