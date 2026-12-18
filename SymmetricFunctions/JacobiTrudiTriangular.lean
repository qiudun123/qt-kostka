module

public import SymmetricFunctions.JacobiTrudi

/-! Every non-leading nonzero Jacobi–Trudi term has strictly larger partition square weight. -/

@[expose] public section

open Module

namespace LeanSF

theorem partitionSquare_ofSums {n : ℕ} (s : Multiset ℕ) (hs : s.sum = n) :
    partitionSquare (Nat.Partition.ofSums n s hs) = (s.map (fun k => k ^ 2)).sum := by
  change ((s.filter (· ≠ 0)).map (fun k => k ^ 2)).sum = _
  clear hs
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons k s ih =>
    by_cases hk : k = 0
    · subst k
      simpa using ih
    · simpa [hk] using ih

def jacobiTrudiPartition {n : ℕ} (μ : Nat.Partition n)
    (σ : Equiv.Perm (Fin (partitionLength μ))) (h : ∀ i, 0 ≤ jacobiTrudiIndex μ σ i) :
    Nat.Partition n := Nat.Partition.ofSums n
      (List.ofFn (fun i => (jacobiTrudiIndex μ σ i).toNat)) (by
        rw [Multiset.sum_coe, List.sum_ofFn]
        exact jacobiTrudiIndex_toNat_sum μ σ h)

theorem jacobiTrudiPartition_square {n : ℕ} (μ : Nat.Partition n)
    (σ : Equiv.Perm (Fin (partitionLength μ))) (h : ∀ i, 0 ≤ jacobiTrudiIndex μ σ i) :
    partitionSquare (jacobiTrudiPartition μ σ h) =
      ∑ i, (jacobiTrudiIndex μ σ i).toNat ^ 2 := by
  rw [jacobiTrudiPartition, partitionSquare_ofSums, Multiset.map_coe, Multiset.sum_coe,
    ← List.ofFn_comp', List.sum_ofFn]

theorem jacobiTrudiPartition_square_gt {n : ℕ} (μ : Nat.Partition n)
    (σ : Equiv.Perm (Fin (partitionLength μ))) (h : ∀ i, 0 ≤ jacobiTrudiIndex μ σ i)
    (hσ : σ ≠ 1) : partitionSquare μ < partitionSquare (jacobiTrudiPartition μ σ h) := by
  have hc : ∀ i, ((jacobiTrudiIndex μ σ i).toNat : ℤ) = jacobiTrudiIndex μ σ i := by
    intro i
    have hi := h i
    omega
  have hs : ((partitionSquare (jacobiTrudiPartition μ σ h)) : ℤ) =
      ∑ i, (jacobiTrudiIndex μ σ i) ^ 2 := by
    rw [jacobiTrudiPartition_square, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_pow, hc i]
  have hlt := jacobiTrudiIndex_square_lt μ σ hσ
  rw [← hs] at hlt
  exact_mod_cast hlt

namespace SymmetricFunction

theorem completeProduct_ofSums (R : Type*) [CommRing R] {n : ℕ}
    (s : Multiset ℕ) (hs : s.sum = n) :
    completeProduct R (Nat.Partition.ofSums n s hs) = (s.map (complete R)).prod := by
  change ((s.filter (· ≠ 0)).map (complete R)).prod = _
  clear hs
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons k s ih =>
    by_cases hk : k = 0
    · subst k
      simpa [complete_zero] using ih
    · simpa [hk] using congrArg (complete R k * ·) ih

theorem jacobiTrudiTerm_eq_completeProduct (R : Type*) [CommRing R] {n : ℕ}
    (μ : Nat.Partition n) (σ : Equiv.Perm (Fin (partitionLength μ)))
    (h : ∀ i, 0 ≤ jacobiTrudiIndex μ σ i) :
    jacobiTrudiTerm R μ σ = completeProduct R (jacobiTrudiPartition μ σ h) := by
  rw [jacobiTrudiPartition, completeProduct_ofSums, Multiset.map_coe, Multiset.prod_coe,
    ← List.ofFn_comp', List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  exact completeInt_of_nonneg R (h i)

noncomputable def homogeneousSchur (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n) :
    homogeneousSubmodule R n := ⟨schur R μ, schur_isHomogeneous R μ⟩

theorem completeBasis_repr_jacobiTrudiTerm_vanish (R : Type*) [CommRing R] {n : ℕ}
    (μ ν : Nat.Partition n) (σ : Equiv.Perm (Fin (partitionLength μ))) (hσ : σ ≠ 1)
    (hw : partitionSquare ν ≤ partitionSquare μ) :
    (completeBasis R n).repr (homogeneousJacobiTrudiTerm R μ σ) ν = 0 := by
  classical
  by_cases h : ∀ i, 0 ≤ jacobiTrudiIndex μ σ i
  · have hne : jacobiTrudiPartition μ σ h ≠ ν := by
      intro heq
      have hlt := jacobiTrudiPartition_square_gt μ σ h hσ
      rw [heq] at hlt
      omega
    have heq : homogeneousJacobiTrudiTerm R μ σ = completeBasis R n (jacobiTrudiPartition μ σ h) := by
      apply Subtype.ext
      change jacobiTrudiTerm R μ σ = (completeBasis R n (jacobiTrudiPartition μ σ h)).val
      rw [completeBasis_eq_product, jacobiTrudiTerm_eq_completeProduct R μ σ h]
    rw [heq, Basis.repr_self, Finsupp.single_apply, ite_eq_right hne]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hz : homogeneousJacobiTrudiTerm R μ σ = 0 :=
      Subtype.ext (jacobiTrudiTerm_eq_zero_of_neg R μ σ (not_le.mp hi))
    rw [hz, map_zero, Finsupp.zero_apply]

theorem completeBasis_repr_schur (R : Type*) [CommRing R] {n : ℕ}
    (μ ν : Nat.Partition n) (hw : partitionSquare ν ≤ partitionSquare μ) :
    (completeBasis R n).repr (homogeneousSchur R μ) ν = if μ = ν then 1 else 0 := by
  classical
  have heq : homogeneousSchur R μ =
      ∑ σ : Equiv.Perm (Fin (partitionLength μ)),
        (((Equiv.Perm.sign σ : ℤ) : R) •
          homogeneousJacobiTrudiTerm R μ σ) := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, Submodule.coe_smul, homogeneousSchur,
      homogeneousJacobiTrudiTerm] using schur_eq_sum R μ
  rw [heq, map_sum]
  simp only [Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (partitionLength μ)))]
  · have hterm : homogeneousJacobiTrudiTerm R μ 1 = completeBasis R n μ := by
      apply Subtype.ext
      change jacobiTrudiTerm R μ 1 = (completeBasis R n μ).val
      rw [jacobiTrudiTerm_one, completeBasis_eq_product]
    simp only [Equiv.Perm.sign_one, Units.val_one,
      Int.cast_one, one_smul, hterm, Basis.repr_self, Finsupp.single_apply]
  · intro σ _ hσ
    rw [map_smul, Finsupp.smul_apply, completeBasis_repr_jacobiTrudiTerm_vanish R μ ν σ hσ hw,
      smul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

end SymmetricFunction
end LeanSF
