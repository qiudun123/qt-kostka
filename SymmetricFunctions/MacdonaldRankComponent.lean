module

public import SymmetricFunctions.FiniteMacdonaldWeightedDegree
public import SymmetricFunctions.FinitePrefixWeight
public import SymmetricFunctions.RankTopComponent

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## MacdonaldD0Dominance -/

section

/-! General dominance triangularity of the actual original D0 in both divided-complete partition bases. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem finiteMacdonaldMatrix_row_coefficient (i : Fin 2) (n : ℕ) (μ ν : Nat.Partition n) :
    (∑ ξ : Nat.Partition n, MvPolynomial.C (macdonaldDParameterMatrix i 0 n μ ξ) *
        MvPolynomial.msymm (Fin (partitionLength ν)) RationalFunction ξ).coeff (partitionRowExponent ν) =
      macdonaldDParameterMatrix i 0 n μ ν := by
  classical
  rw [← partitionRowSym_exponent]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, coeff_msymm_of_sym,
    partitionRowSym_shape, mul_ite, mul_one, mul_zero]
  simp

theorem macdonaldDParameterMatrix_dominance (i : Fin 2) (n : ℕ) (μ ν : Nat.Partition n)
    (h : macdonaldDParameterMatrix i 0 n μ ν ≠ 0) : partitionDominanceLE ν μ := by
  intro k
  let σ := Fin (partitionLength ν)
  let s := finitePrefix (partitionLength ν) k
  let w := subsetWeight s
  let Q : MvPolynomial σ RationalFunction := ∑ ξ : Nat.Partition n,
    MvPolynomial.C (macdonaldDParameterMatrix i 0 n μ ξ) * MvPolynomial.msymm σ RationalFunction ξ
  have hc : Q.coeff (partitionRowExponent ν) ≠ 0 := by
    change (∑ ξ : Nat.Partition n, MvPolynomial.C (macdonaldDParameterMatrix i 0 n μ ξ) *
      MvPolynomial.msymm (Fin (partitionLength ν)) RationalFunction ξ).coeff (partitionRowExponent ν) ≠ 0
    rw [finiteMacdonaldMatrix_row_coefficient]
    exact h
  have hlo : partitionRowPrefix ν k ≤ MvPolynomial.weightedTotalDegree w Q := by
    have hb := MvPolynomial.le_weightedTotalDegree w (MvPolynomial.mem_support_iff.mpr hc)
    change Finsupp.weight (subsetWeight (finitePrefix (partitionLength ν) k)) (partitionRowExponent ν) ≤ _ at hb
    rwa [weight_partitionRowExponent_prefix] at hb
  have hstep := weightedDegree_finiteMacdonaldMatrix_le σ w i μ
  change MvPolynomial.weightedTotalDegree w Q ≤
    MvPolynomial.weightedTotalDegree w (MvPolynomial.msymm σ RationalFunction μ) at hstep
  exact hlo.trans (hstep.trans (weightedDegree_msymm_subset_le RationalFunction σ μ s k
    (card_finitePrefix_le (partitionLength ν) k)))

theorem macdonaldDParameterMatrix_eq_zero_of_not_dominance (i : Fin 2) (n : ℕ)
    (μ ν : Nat.Partition n) (h : ¬ partitionDominanceLE ν μ) : macdonaldDParameterMatrix i 0 n μ ν = 0 := by
  by_contra hn
  exact h (macdonaldDParameterMatrix_dominance i n μ ν hn)

theorem macdonaldD_parameterCompleteProduct_eq_sum_dominating (i : Fin 2) (n : ℕ) (ν : Nat.Partition n) :
    macdonaldD 0 (parameterCompleteProduct i ν) =
      ∑ μ : Nat.Partition n with partitionDominanceLE ν μ,
        macdonaldDParameterMatrix i 0 n μ ν • parameterCompleteProduct i μ := by
  classical
  rw [macdonaldD_parameterCompleteProduct_eq_sum i 0 n ν]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro μ _ hnot
  have h : ¬ partitionDominanceLE ν μ := fun hμ => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ⟩)
  rw [macdonaldDParameterMatrix_eq_zero_of_not_dominance i n μ ν h, zero_smul]

end LeanSF.CoefficientField

end

/-! ## MacdonaldRankComponent -/

section

/-! The actual msymm and actual D0 matrix row have explicit highest rank-weight components at the canonical partition exponent. -/

@[expose] public section

namespace LeanSF

open PolynomialWeight

theorem partitionRowExponent_degree {n : ℕ} (μ : Nat.Partition n) : (partitionRowExponent μ).degree = n := by
  rw [← partitionRowSym_exponent]
  exact symExponent_degree (partitionRowSym μ)

theorem msymm_prefixDegree_le (R : Type*) [CommSemiring R] {n : ℕ} (μ : Nat.Partition n) (k : ℕ) :
    MvPolynomial.weightedTotalDegree (subsetWeight (finitePrefix (partitionLength μ) k))
        (MvPolynomial.msymm (Fin (partitionLength μ)) R μ) ≤ exponentPrefix (partitionRowExponent μ) k := by
  change _ ≤ Finsupp.weight (subsetWeight (finitePrefix (partitionLength μ) k)) (partitionRowExponent μ)
  rw [weight_partitionRowExponent_prefix]
  exact weightedDegree_msymm_subset_le R _ μ _ k (card_finitePrefix_le _ k)

theorem msymm_rankDegree_le (R : Type*) [CommSemiring R] {n : ℕ} (μ : Nat.Partition n) :
    MvPolynomial.weightedTotalDegree (rankWeight (partitionLength μ))
        (MvPolynomial.msymm (Fin (partitionLength μ)) R μ) ≤
      Finsupp.weight (rankWeight (partitionLength μ)) (partitionRowExponent μ) :=
  weightedDegree_rank_of_prefix_bounds R _ _ _ (fun k _ => msymm_prefixDegree_le R μ k)

theorem msymm_rankComponent (R : Type*) [CommSemiring R] {n : ℕ} (μ : Nat.Partition n) :
    MvPolynomial.weightedHomogeneousComponent (rankWeight (partitionLength μ))
        (Finsupp.weight (rankWeight (partitionLength μ)) (partitionRowExponent μ))
          (MvPolynomial.msymm (Fin (partitionLength μ)) R μ) =
      MvPolynomial.monomial (partitionRowExponent μ) 1 := by
  rw [rankComponent_of_prefix_bounds R _ _ _
    (by rw [partitionRowExponent_degree]; exact msymm_isHomogeneous μ)
    (fun k _ => msymm_prefixDegree_le R μ k)]
  rw [← partitionRowSym_exponent, coeff_msymm_of_sym, partitionRowSym_shape, ite_eq_left rfl]

namespace CoefficientField

theorem macdonaldMatrix_prefixDegree_le (i : Fin 2) (n : ℕ) (μ : Nat.Partition n) (k : ℕ) :
    MvPolynomial.weightedTotalDegree (subsetWeight (finitePrefix (partitionLength μ) k))
        (∑ ν : Nat.Partition n, MvPolynomial.C (macdonaldDParameterMatrix i 0 n μ ν) *
          MvPolynomial.msymm (Fin (partitionLength μ)) RationalFunction ν) ≤
      exponentPrefix (partitionRowExponent μ) k :=
  (weightedDegree_finiteMacdonaldMatrix_le _ _ i μ).trans (msymm_prefixDegree_le RationalFunction μ k)

theorem macdonaldMatrix_rankDegree_le (i : Fin 2) (n : ℕ) (μ : Nat.Partition n) :
    MvPolynomial.weightedTotalDegree (rankWeight (partitionLength μ))
        (∑ ν : Nat.Partition n, MvPolynomial.C (macdonaldDParameterMatrix i 0 n μ ν) *
          MvPolynomial.msymm (Fin (partitionLength μ)) RationalFunction ν) ≤
      Finsupp.weight (rankWeight (partitionLength μ)) (partitionRowExponent μ) :=
  weightedDegree_rank_of_prefix_bounds RationalFunction _ _ _ (fun k _ => macdonaldMatrix_prefixDegree_le i n μ k)

theorem macdonaldMatrix_rankComponent (i : Fin 2) (n : ℕ) (μ : Nat.Partition n) :
    MvPolynomial.weightedHomogeneousComponent (rankWeight (partitionLength μ))
        (Finsupp.weight (rankWeight (partitionLength μ)) (partitionRowExponent μ))
          (∑ ν : Nat.Partition n, MvPolynomial.C (macdonaldDParameterMatrix i 0 n μ ν) *
            MvPolynomial.msymm (Fin (partitionLength μ)) RationalFunction ν) =
      MvPolynomial.monomial (partitionRowExponent μ) (macdonaldDParameterMatrix i 0 n μ μ) := by
  rw [rankComponent_of_prefix_bounds RationalFunction _ _ _
    (by
      rw [partitionRowExponent_degree]
      apply MvPolynomial.IsHomogeneous.sum
      intro ν _
      exact (msymm_isHomogeneous (R := RationalFunction) ν).C_mul _)
    (fun k _ => macdonaldMatrix_prefixDegree_le i n μ k)]
  rw [finiteMacdonaldMatrix_row_coefficient]

end CoefficientField
end LeanSF

end

