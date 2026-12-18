module

public import SymmetricFunctions.PartitionRows
public import SymmetricFunctions.MonomialCoefficients

/-! A canonical monomial of each partition shape in every alphabet with at least degree many letters. -/

@[expose] public section

namespace LeanSF

theorem partitionLength_le_degree {n : ℕ} (μ : Nat.Partition n) : partitionLength μ ≤ n := by
  calc
    partitionLength μ = ∑ _ : Fin (partitionLength μ), 1 := by simp
    _ ≤ ∑ i, partitionRow μ i := Finset.sum_le_sum (fun i _ => partitionRow_pos μ i)
    _ = n := partitionRow_sum μ

theorem partition_ofSym_map_injective {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {n : ℕ} (a : Sym σ n) (f : σ → τ) (hf : Function.Injective f) :
    Nat.Partition.ofSym (a.map f) = Nat.Partition.ofSym a := by
  apply Nat.Partition.ext
  simp only [Nat.Partition.ofSym, Sym.val_eq_coe, Sym.coe_map,
    Multiset.dedup_map_of_injective hf, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _
  exact Multiset.count_map_eq_count' f a.val hf i

noncomputable def partitionRowExponent {n : ℕ} (μ : Nat.Partition n) :
    Fin (partitionLength μ) →₀ ℕ := Finsupp.equivFunOnFinite.symm (partitionRow μ)

@[simp] theorem partitionRowExponent_apply {n : ℕ} (μ : Nat.Partition n)
    (i : Fin (partitionLength μ)) : partitionRowExponent μ i = partitionRow μ i := rfl

noncomputable def partitionRowSym {n : ℕ} (μ : Nat.Partition n) :
    Sym (Fin (partitionLength μ)) n :=
  ⟨(partitionRowExponent μ).toMultiset, by
    rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact partitionRow_sum μ⟩

theorem partitionRowSym_shape {n : ℕ} (μ : Nat.Partition n) :
    Nat.Partition.ofSym (partitionRowSym μ) = μ := by
  have hs : (partitionRowExponent μ).support = Finset.univ := by
    ext i
    simp only [Finsupp.mem_support_iff, partitionRowExponent_apply, Finset.mem_univ, iff_true]
    exact (partitionRow_pos μ i).ne'
  apply Nat.Partition.ext
  change ((partitionRowExponent μ).toMultiset.dedup.map
    (fun i => (partitionRowExponent μ).toMultiset.count i)) = μ.parts
  simp_rw [Finsupp.count_toMultiset]
  rw [← Multiset.toFinset_val, Finsupp.toFinset_toMultiset, hs]
  change Finset.univ.val.map (partitionRow μ) = μ.parts
  rw [Fin.univ_val_map, partitionRow_multiset]

noncomputable def partitionAlphabetSym (m : ℕ) {n : ℕ} (μ : Nat.Partition n) (hnm : n ≤ m) :
    Sym (Fin m) n := (partitionRowSym μ).map (Fin.castLE ((partitionLength_le_degree μ).trans hnm))

theorem partitionAlphabetSym_shape (m : ℕ) {n : ℕ} (μ : Nat.Partition n) (hnm : n ≤ m) :
    Nat.Partition.ofSym (partitionAlphabetSym m μ hnm) = μ := by
  rw [partitionAlphabetSym, partition_ofSym_map_injective, partitionRowSym_shape]
  intro i j hij
  apply Fin.ext
  exact congrArg (fun k : Fin m => k.val) hij

end LeanSF
