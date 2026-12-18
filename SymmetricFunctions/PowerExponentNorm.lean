module

public import SymmetricFunctions.PartitionNorms

/-! The power-coordinate version of z_mu and its exact multiplicity recursion. -/

@[expose] public section

namespace LeanSF

def powerExponentZ (s : ℕ →₀ ℕ) : ℕ := s.prod (fun i m => (i + 1) ^ m * m.factorial)

@[simp] theorem powerExponentZ_zero : powerExponentZ 0 = 1 := by simp [powerExponentZ]

theorem powerExponentZ_pos (s : ℕ →₀ ℕ) : 0 < powerExponentZ s := by
  apply Nat.pos_of_ne_zero
  unfold powerExponentZ Finsupp.prod
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact mul_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero i)) (Nat.factorial_pos _).ne'

theorem mapDomain_toFinsupp {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (s : Multiset σ) (f : σ → τ) : s.toFinsupp.mapDomain f = (s.map f).toFinsupp := by
  have h := Finsupp.toMultiset_map s.toFinsupp f
  rw [Multiset.toFinsupp_toMultiset] at h
  exact ((congrArg Multiset.toFinsupp h).trans (Finsupp.toMultiset_toFinsupp _)).symm

theorem powerExponentZ_partition {n : ℕ} (μ : Nat.Partition n) :
    powerExponentZ (partitionExponent μ) = partitionZ μ := by
  have hm : (partitionExponent μ).mapDomain Nat.succ = μ.parts.toFinsupp := by
    rw [partitionExponent, mapDomain_toFinsupp, Multiset.map_map, partition_parts_succ_pred]
  unfold powerExponentZ partitionZ
  rw [← hm, Finsupp.prod_mapDomain_index_inj Nat.succ_injective]

theorem powerExponentZ_add_single (s : ℕ →₀ ℕ) (i : ℕ) :
    powerExponentZ (s + Finsupp.single i 1) = (i + 1) * (s i + 1) * powerExponentZ s := by
  classical
  let t := insert i s.support
  let h : ℕ → ℕ → ℕ := fun j m => (j + 1) ^ m * m.factorial
  have hs : s.support ⊆ t := Finset.subset_insert _ _
  have hs' : (s + Finsupp.single i 1).support ⊆ t := by
    intro j hj
    by_cases hji : j = i
    · subst j
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      simpa [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, hji, Ne.symm hji] using hj
  have hz : ∀ j ∈ t, h j 0 = 1 := by intro j _; simp [h]
  have hi : i ∈ t := Finset.mem_insert_self _ _
  have hp : (∏ j ∈ t.erase i, h j ((s + Finsupp.single i 1 : ℕ →₀ ℕ) j)) =
      ∏ j ∈ t.erase i, h j (s j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, add_zero]
  change (s + Finsupp.single i 1).prod h = (i + 1) * (s i + 1) * s.prod h
  rw [Finsupp.prod_of_support_subset _ hs' h hz, Finsupp.prod_of_support_subset _ hs h hz]
  rw [← Finset.mul_prod_erase t (fun j => h j ((s + Finsupp.single i 1 : ℕ →₀ ℕ) j)) hi,
    ← Finset.mul_prod_erase t (fun j => h j (s j)) hi, hp]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, h]
  rw [pow_succ, Nat.factorial_succ]
  ring

theorem powerExponentZ_sub_single (s : ℕ →₀ ℕ) (i : ℕ) (hi : 0 < s i) :
    powerExponentZ s = (i + 1) * s i * powerExponentZ (s - Finsupp.single i 1) := by
  have hle : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr hi
  have hs : s - Finsupp.single i 1 + Finsupp.single i 1 = s := tsub_add_cancel_of_le hle
  have hv : (s - Finsupp.single i 1 : ℕ →₀ ℕ) i + 1 = s i := by
    simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using congrArg (fun t : ℕ →₀ ℕ => t i) hs
  have h := powerExponentZ_add_single (s - Finsupp.single i 1) i
  rw [hs, hv] at h
  exact h

theorem inverse_powerExponentZ_sub_single (s : ℕ →₀ ℕ) (i : ℕ) (hi : 0 < s i) :
    ((powerExponentZ (s - Finsupp.single i 1) : ℚ))⁻¹ =
      ((i + 1 : ℕ) : ℚ) * (s i : ℚ) * (powerExponentZ s : ℚ)⁻¹ := by
  have hz : (powerExponentZ s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (powerExponentZ_pos s).ne'
  have hz' : (powerExponentZ (s - Finsupp.single i 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (powerExponentZ_pos _).ne'
  have hr : (powerExponentZ s : ℚ) =
      ((i + 1 : ℕ) : ℚ) * (s i : ℚ) * (powerExponentZ (s - Finsupp.single i 1) : ℚ) := by
    exact_mod_cast powerExponentZ_sub_single s i hi
  apply (eq_mul_inv_iff_mul_eq₀ hz).mpr
  rw [hr]
  calc
    _ = (((i + 1 : ℕ) : ℚ) * (s i : ℚ)) *
        ((powerExponentZ (s - Finsupp.single i 1) : ℚ)⁻¹ *
          (powerExponentZ (s - Finsupp.single i 1) : ℚ)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hz', mul_one]

theorem powerWeight_eq_zero (s : ℕ →₀ ℕ) (hs : Finsupp.weight Nat.succ s = 0) : s = 0 := by
  apply Finsupp.ext
  intro i
  by_contra hi
  have hle := Finsupp.le_weight_of_ne_zero' Nat.succ hi
  rw [hs] at hle
  omega

theorem powerWeight_sub_single (s : ℕ →₀ ℕ) (i : ℕ) (hi : 0 < s i) :
    Finsupp.weight Nat.succ (s - Finsupp.single i 1) = Finsupp.weight Nat.succ s - (i + 1) := by
  have hle : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr hi
  have h := congrArg (Finsupp.weight Nat.succ) (tsub_add_cancel_of_le hle)
  simp only [map_add, Finsupp.weight_single, one_smul] at h
  omega

theorem powerWeight_sum_range (s : ℕ →₀ ℕ) (n : ℕ) (hs : Finsupp.weight Nat.succ s = n) :
    ∑ i ∈ Finset.range n, (i + 1) * s i = n := by
  have hsub : s.support ⊆ Finset.range n := by
    intro i hi
    have h := Finsupp.le_weight_of_ne_zero' Nat.succ (Finsupp.mem_support_iff.mp hi)
    rw [hs] at h
    exact Finset.mem_range.mpr (Nat.lt_of_succ_le h)
  have hsum := s.sum_of_support_subset hsub (fun i k => k * (i + 1)) (by intro i _; simp)
  have hw : s.sum (fun i k => k * (i + 1)) = n := by
    simpa only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using hs
  rw [hsum] at hw
  simpa only [mul_comm] using hw

end LeanSF
