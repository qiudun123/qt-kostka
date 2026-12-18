module

public import SymmetricFunctions.RankWeights
public import SymmetricFunctions.WeightedTopComponent

/-! Prefix degree bounds and ordinary homogeneous degree force a unique actual highest rank-weight exponent. -/

@[expose] public section

namespace LeanSF.PolynomialWeight

variable (R : Type*) [CommSemiring R]

theorem weightedDegree_rank_of_prefix_bounds (N : ℕ) (P : MvPolynomial (Fin N) R) (e : Fin N →₀ ℕ)
    (hp : ∀ k < N, MvPolynomial.weightedTotalDegree (subsetWeight (finitePrefix N k)) P ≤ exponentPrefix e k) :
    MvPolynomial.weightedTotalDegree (rankWeight N) P ≤ Finsupp.weight (rankWeight N) e := by
  rw [MvPolynomial.weightedTotalDegree]
  apply Finset.sup_le_iff.mpr
  intro d hd
  rw [weight_rankWeight, weight_rankWeight]
  apply Finset.sum_le_sum
  intro k hk
  exact (MvPolynomial.le_weightedTotalDegree (subsetWeight (finitePrefix N k)) hd).trans
    (hp k (Finset.mem_range.mp hk))

theorem rankComponent_of_prefix_bounds (N : ℕ) (P : MvPolynomial (Fin N) R) (e : Fin N →₀ ℕ)
    (hP : P.IsHomogeneous e.degree)
    (hp : ∀ k < N, MvPolynomial.weightedTotalDegree (subsetWeight (finitePrefix N k)) P ≤ exponentPrefix e k) :
    MvPolynomial.weightedHomogeneousComponent (rankWeight N) (Finsupp.weight (rankWeight N) e) P =
      MvPolynomial.monomial e (P.coeff e) := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_monomial]
  by_cases hd : d = e
  · subst d
    simp
  · rw [ite_eq_right (Ne.symm hd)]
    by_cases hc : P.coeff d = 0
    · rw [hc]
      exact ite_self _
    · have hn : d.degree = e.degree := by
        by_contra h
        exact hc (hP.coeff_eq_zero h)
      have hpre : ∀ k < N, exponentPrefix d k ≤ exponentPrefix e k := by
        intro k hk
        exact (MvPolynomial.le_weightedTotalDegree (subsetWeight (finitePrefix N k))
          (MvPolynomial.mem_support_iff.mpr hc)).trans (hp k hk)
      exact ite_eq_right (fun hw => hd (exponent_eq_of_prefix_and_rank d e hn hpre hw))

end LeanSF.PolynomialWeight
