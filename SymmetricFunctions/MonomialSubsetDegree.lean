module

public import SymmetricFunctions.PartitionPrefixSum
public import SymmetricFunctions.WeightedPolynomialDegree

/-! The actual monomial symmetric polynomial has subset weighted degree at most its sorted partition row prefix. -/

@[expose] public section

namespace LeanSF

def subsetWeight {σ : Type*} [DecidableEq σ] (s : Finset σ) (j : σ) : ℕ := if j ∈ s then 1 else 0

theorem weight_subsetWeight {σ : Type*} [Fintype σ] [DecidableEq σ] (s : Finset σ) (d : σ →₀ ℕ) :
    Finsupp.weight (subsetWeight s) d = ∑ j ∈ s, d j := by
  classical
  simp [Finsupp.weight_eq_sum, subsetWeight, apply_ite]

theorem weightedDegree_msymm_subset_le (R σ : Type*) [CommSemiring R] [Fintype σ] [DecidableEq σ]
    {n : ℕ} (μ : Nat.Partition n) (s : Finset σ) (k : ℕ) (hs : s.card ≤ k) :
    MvPolynomial.weightedTotalDegree (subsetWeight s) (MvPolynomial.msymm σ R μ) ≤ partitionRowPrefix μ k := by
  classical
  rw [MvPolynomial.weightedTotalDegree]
  apply Finset.sup_le_iff.mpr
  intro d hd
  have hc := MvPolynomial.mem_support_iff.mp hd
  have hn : d.degree = n := by
    by_contra h
    exact hc ((msymm_isHomogeneous (R := R) μ).coeff_eq_zero h)
  have hm := coeff_msymm_of_sym (R := R) (exponentSym d hn) μ
  rw [exponentSym_exponent] at hm
  have he : Nat.Partition.ofSym (exponentSym d hn) = μ := by
    by_contra h
    rw [ite_eq_right h] at hm
    exact hc hm
  rw [weight_subsetWeight]
  have hb := sum_exponent_le_partitionRowPrefix d hn s k hs
  rwa [he] at hb

end LeanSF
