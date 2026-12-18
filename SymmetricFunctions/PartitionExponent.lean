module

public import SymmetricFunctions.Grading
public import Mathlib.Data.Finsupp.Multiset

/-! Partitions correspond exactly to exponent vectors of elementary weighted degree n. -/

@[expose] public section

namespace LeanSF

theorem weight_toFinsupp {σ : Type*} [DecidableEq σ] (w : σ → ℕ) (s : Multiset σ) :
    Finsupp.weight w s.toFinsupp = (s.map w).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons i s ih =>
    have hs : (i ::ₘ s).toFinsupp = Finsupp.single i 1 + s.toFinsupp := by
      rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]
    rw [hs, map_add, Finsupp.weight_single, one_smul, ih]
    simp only [Multiset.map_cons, Multiset.sum_cons]

theorem weight_eq_sum_map_toMultiset {σ : Type*} [DecidableEq σ]
    (w : σ → ℕ) (s : σ →₀ ℕ) : Finsupp.weight w s = (s.toMultiset.map w).sum := by
  have hs : s.toMultiset.toFinsupp = s := Multiset.toFinsupp.apply_symm_apply s
  simpa only [hs] using weight_toFinsupp w s.toMultiset

def partitionExponent {n : ℕ} (μ : Nat.Partition n) : ℕ →₀ ℕ :=
  (μ.parts.map Nat.pred).toFinsupp

theorem partition_parts_succ_pred {n : ℕ} (μ : Nat.Partition n) :
    μ.parts.map (Nat.succ ∘ Nat.pred) = μ.parts := by
  trans μ.parts.map id
  · apply Multiset.map_congr rfl
    intro i hi
    exact Nat.succ_pred_eq_of_pos (μ.parts_pos hi)
  · exact Multiset.map_id _

theorem partitionExponent_weight {n : ℕ} (μ : Nat.Partition n) :
    Finsupp.weight Nat.succ (partitionExponent μ) = n := by
  rw [partitionExponent, weight_toFinsupp, Multiset.map_map, partition_parts_succ_pred, μ.parts_sum]

def partitionOfExponent {n : ℕ} (s : ℕ →₀ ℕ) (hs : Finsupp.weight Nat.succ s = n) : Nat.Partition n where
  parts := s.toMultiset.map Nat.succ
  parts_pos := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hi
    exact Nat.succ_pos j
  parts_sum := (weight_eq_sum_map_toMultiset Nat.succ s).symm.trans hs

theorem partitionExponent_partitionOfExponent {n : ℕ} (s : ℕ →₀ ℕ)
    (hs : Finsupp.weight Nat.succ s = n) : partitionExponent (partitionOfExponent s hs) = s := by
  simp only [partitionExponent, partitionOfExponent, Multiset.map_map, Function.comp_def,
    Nat.pred_succ]
  rw [Multiset.map_id']
  exact Multiset.toFinsupp.apply_symm_apply s

theorem partitionOfExponent_partitionExponent {n : ℕ} (μ : Nat.Partition n) :
    partitionOfExponent (partitionExponent μ) (partitionExponent_weight μ) = μ := by
  apply Nat.Partition.ext
  simp only [partitionOfExponent, partitionExponent, Multiset.toFinsupp_toMultiset,
    Multiset.map_map, partition_parts_succ_pred]

def partitionExponentEquiv (n : ℕ) :
    Nat.Partition n ≃ {s : ℕ →₀ ℕ // Finsupp.weight Nat.succ s = n} where
  toFun μ := ⟨partitionExponent μ, partitionExponent_weight μ⟩
  invFun s := partitionOfExponent s.val s.property
  left_inv := partitionOfExponent_partitionExponent
  right_inv s := Subtype.ext (partitionExponent_partitionOfExponent s.val s.property)

theorem weightedExponents_finite (n : ℕ) :
    {s : ℕ →₀ ℕ | Finsupp.weight Nat.succ s = n}.Finite := by
  apply (Set.finite_range (fun μ : Nat.Partition n => partitionExponent μ)).subset
  intro s hs
  exact ⟨partitionOfExponent s hs, partitionExponent_partitionOfExponent s hs⟩

end LeanSF
