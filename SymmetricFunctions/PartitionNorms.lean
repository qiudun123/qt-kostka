module

public import SymmetricFunctions.PartitionProducts
public import SymmetricFunctions.CoefficientField

/-! Positive z_mu and the nonzero diagonal norms for the standard Macdonald pairings. -/

@[expose] public section

namespace LeanSF

def partitionZ {n : ℕ} (μ : Nat.Partition n) : ℕ :=
  μ.parts.toFinsupp.prod (fun i m => i ^ m * m.factorial)

theorem partitionZ_pos {n : ℕ} (μ : Nat.Partition n) : 0 < partitionZ μ := by
  apply Nat.pos_of_ne_zero
  unfold partitionZ Finsupp.prod
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have hm : i ∈ μ.parts := by
    simpa only [Multiset.toFinsupp_support, Multiset.mem_toFinset] using hi
  exact mul_ne_zero (pow_ne_zero _ (μ.parts_pos hm).ne') (Nat.factorial_pos _).ne'

namespace CoefficientField

noncomputable def hallNorm {n : ℕ} (μ : Nat.Partition n) : RationalFunction := partitionZ μ

theorem hallNorm_ne_zero {n : ℕ} (μ : Nat.Partition n) : hallNorm μ ≠ 0 :=
  Nat.cast_ne_zero.mpr (partitionZ_pos μ).ne'

noncomputable def macdonaldNorm {n : ℕ} (μ : Nat.Partition n) : RationalFunction :=
  hallNorm μ * (μ.parts.map (fun i => (1 - q ^ i) / (1 - t ^ i))).prod

theorem macdonaldNorm_ne_zero {n : ℕ} (μ : Nat.Partition n) : macdonaldNorm μ ≠ 0 := by
  apply mul_ne_zero (hallNorm_ne_zero μ)
  apply Multiset.prod_ne_zero
  intro hz
  obtain ⟨i, hi, hzero⟩ := Multiset.mem_map.mp hz
  exact div_ne_zero (one_sub_parameter_pow_ne_zero 0 i (μ.parts_pos hi))
    (one_sub_parameter_pow_ne_zero 1 i (μ.parts_pos hi)) hzero

noncomputable def starNorm {n : ℕ} (μ : Nat.Partition n) : RationalFunction :=
  (-1) ^ (n - μ.parts.card) * hallNorm μ *
    (μ.parts.map (fun i => (1 - q ^ i) * (1 - t ^ i))).prod

theorem starNorm_ne_zero {n : ℕ} (μ : Nat.Partition n) : starNorm μ ≠ 0 := by
  apply mul_ne_zero
  · exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hallNorm_ne_zero μ)
  · apply Multiset.prod_ne_zero
    intro hz
    obtain ⟨i, hi, hzero⟩ := Multiset.mem_map.mp hz
    exact mul_ne_zero (one_sub_parameter_pow_ne_zero 0 i (μ.parts_pos hi))
      (one_sub_parameter_pow_ne_zero 1 i (μ.parts_pos hi)) hzero

end CoefficientField
end LeanSF
