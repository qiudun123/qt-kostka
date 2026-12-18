module

public import SymmetricFunctions.JacobiTrudiTriangular
public import SymmetricFunctions.PermutationPrefixSum
public import SymmetricFunctions.PartitionSelectedSum

/-! Every actual nonzero Jacobi-Trudi term produces a partition dominating the original partition. -/

@[expose] public section

namespace LeanSF

theorem jacobiTrudiIndex_prefix_ge {n : ℕ} (μ : Nat.Partition n)
    (σ : Equiv.Perm (Fin (partitionLength μ))) (h : ∀ i, 0 ≤ jacobiTrudiIndex μ σ i)
    (k : ℕ) : partitionRowPrefix μ k ≤
      ∑ i ∈ finitePrefix (partitionLength μ) k, (jacobiTrudiIndex μ σ i).toNat := by
  let s := finitePrefix (partitionLength μ) k
  have hrows : (∑ i ∈ s, partitionRow μ i) = partitionRowPrefix μ k := by
    have hr := weight_partitionRowExponent_prefix μ k
    rw [weight_subsetWeight] at hr
    exact hr
  rw [← hrows]
  have hp := sum_finitePrefix_perm_values (partitionLength μ) σ k
  have hpZ : (∑ i ∈ s, (i.val : ℤ)) ≤ ∑ i ∈ s, ((σ i).val : ℤ) := by exact_mod_cast hp
  have hc (i) : ((jacobiTrudiIndex μ σ i).toNat : ℤ) = jacobiTrudiIndex μ σ i :=
    Int.toNat_of_nonneg (h i)
  have hs : (∑ i ∈ s, ((jacobiTrudiIndex μ σ i).toNat : ℤ)) =
      (∑ i ∈ s, (partitionRow μ i : ℤ)) - (∑ i ∈ s, (i.val : ℤ)) +
        ∑ i ∈ s, ((σ i).val : ℤ) := by
    calc
      (∑ i ∈ s, ((jacobiTrudiIndex μ σ i).toNat : ℤ)) =
          ∑ i ∈ s, jacobiTrudiIndex μ σ i := Finset.sum_congr rfl (fun i _ => hc i)
      _ = _ := by simp only [jacobiTrudiIndex, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hz : (∑ i ∈ s, (partitionRow μ i : ℤ)) ≤
      ∑ i ∈ s, ((jacobiTrudiIndex μ σ i).toNat : ℤ) := by omega
  exact_mod_cast hz

theorem jacobiTrudiPartition_dominance {n : ℕ} (μ : Nat.Partition n)
    (σ : Equiv.Perm (Fin (partitionLength μ))) (h : ∀ i, 0 ≤ jacobiTrudiIndex μ σ i) :
    partitionDominanceLE μ (jacobiTrudiPartition μ σ h) := by
  intro k
  apply (jacobiTrudiIndex_prefix_ge μ σ h k).trans
  let f := fun i => (jacobiTrudiIndex μ σ i).toNat
  let s := finitePrefix (partitionLength μ) k
  have ht : s.val.map f ≤ (List.ofFn f : Multiset ℕ) := by
    rw [← Fin.univ_val_map]
    exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ s))
  have hs : (List.ofFn f : Multiset ℕ).sum = n := by
    rw [Multiset.sum_coe, List.sum_ofFn]
    exact jacobiTrudiIndex_toNat_sum μ σ h
  change (∑ i ∈ s, f i) ≤ partitionRowPrefix (Nat.Partition.ofSums n _ _) k
  exact selected_sum_le_ofSums_prefix _ _ hs ht k
    (by simpa only [Multiset.card_map, Finset.card_val] using card_finitePrefix_le (partitionLength μ) k)

namespace SymmetricFunction

theorem completeBasis_repr_jacobiTrudiTerm_eq_zero_of_not_dominance
    (R : Type*) [CommRing R] {n : ℕ} (μ ν : Nat.Partition n)
    (σ : Equiv.Perm (Fin (partitionLength μ))) (hnot : ¬ partitionDominanceLE μ ν) :
    (completeBasis R n).repr (homogeneousJacobiTrudiTerm R μ σ) ν = 0 := by
  classical
  by_cases h : ∀ i, 0 ≤ jacobiTrudiIndex μ σ i
  · have hne : jacobiTrudiPartition μ σ h ≠ ν := by
      intro he
      exact hnot (he ▸ jacobiTrudiPartition_dominance μ σ h)
    have heq : homogeneousJacobiTrudiTerm R μ σ = completeBasis R n (jacobiTrudiPartition μ σ h) := by
      apply Subtype.ext
      change jacobiTrudiTerm R μ σ = (completeBasis R n (jacobiTrudiPartition μ σ h)).val
      rw [completeBasis_eq_product, jacobiTrudiTerm_eq_completeProduct R μ σ h]
    rw [heq, Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right hne]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hz : homogeneousJacobiTrudiTerm R μ σ = 0 :=
      Subtype.ext (jacobiTrudiTerm_eq_zero_of_neg R μ σ (not_le.mp hi))
    rw [hz, map_zero, Finsupp.zero_apply]

theorem completeBasis_repr_schur_eq_zero_of_not_dominance
    (R : Type*) [CommRing R] {n : ℕ} (μ ν : Nat.Partition n)
    (hnot : ¬ partitionDominanceLE μ ν) :
    (completeBasis R n).repr (homogeneousSchur R μ) ν = 0 := by
  have heq : homogeneousSchur R μ = ∑ σ : Equiv.Perm (Fin (partitionLength μ)),
      (((Equiv.Perm.sign σ : ℤ) : R) • homogeneousJacobiTrudiTerm R μ σ) := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, Submodule.coe_smul, homogeneousSchur,
      homogeneousJacobiTrudiTerm] using schur_eq_sum R μ
  rw [heq, map_sum]
  simp only [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro σ _
  rw [map_smul, Finsupp.smul_apply,
    completeBasis_repr_jacobiTrudiTerm_eq_zero_of_not_dominance R μ ν σ hnot, smul_zero]

theorem completeBasis_repr_schur_dominance (R : Type*) [CommRing R] {n : ℕ}
    (μ ν : Nat.Partition n) (h : (completeBasis R n).repr (homogeneousSchur R μ) ν ≠ 0) :
    partitionDominanceLE μ ν := by
  by_contra hn
  exact h (completeBasis_repr_schur_eq_zero_of_not_dominance R μ ν hn)

end SymmetricFunction
end LeanSF
