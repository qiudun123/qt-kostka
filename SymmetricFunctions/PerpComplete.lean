module

public import SymmetricFunctions.CompletePowerDerivative
public import SymmetricFunctions.OneAlphabetFunctions

/-! Every homogeneous Hall multiplication adjoint acts explicitly on a complete function. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem perp_powerSum_complete (R : Type*) [CommRing R] [Algebra ℚ R] (j : ℕ+) (n : ℕ) :
    perp R (powerSum R j) (complete R n) = if (j : ℕ) ≤ n then complete R (n - j) else 0 := by
  have h := perp_powerSumAux_complete R ((j : ℕ) - 1) n
  have hj : (j : ℕ) - 1 + 1 = (j : ℕ) := Nat.sub_add_cancel j.property
  rw [hj] at h
  exact h

theorem perp_powerMultiset_complete (R : Type*) [CommRing R] [Algebra ℚ R]
    (s : Multiset ℕ) (hs : ∀ j ∈ s, 0 < j) (n : ℕ) :
    perp R (s.map (powerSumAux R)).prod (complete R n) =
      if s.sum ≤ n then complete R (n - s.sum) else 0 := by
  induction s using Multiset.induction_on generalizing n with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero, perp_one, LinearMap.id_apply,
      Multiset.sum_zero, Nat.zero_le, ite_true, Nat.sub_zero]
  | @cons j s ih =>
    have hj : 0 < j := hs j (Multiset.mem_cons_self j s)
    have hs' : ∀ k ∈ s, 0 < k := fun k hk => hs k (Multiset.mem_cons_of_mem hk)
    have hp := perp_powerSumAux_complete R (j - 1) n
    rw [Nat.sub_add_cancel hj] at hp
    rw [Multiset.map_cons, Multiset.prod_cons, perp_mul, LinearMap.comp_apply, hp, Multiset.sum_cons]
    by_cases hjn : j ≤ n
    · rw [ite_eq_left hjn, ih hs']
      have hsn : s.sum ≤ n - j ↔ j + s.sum ≤ n := by omega
      simp only [hsn]
      split_ifs with h
      · congr 1
        omega
      · rfl
    · rw [ite_eq_right hjn, map_zero, ite_eq_right (by omega)]

theorem perp_powerProduct_complete (R : Type*) [CommRing R] [Algebra ℚ R]
    {d : ℕ} (μ : Nat.Partition d) (n : ℕ) :
    perp R (powerProduct R μ) (complete R n) = if d ≤ n then complete R (n - d) else 0 := by
  simpa only [powerProduct, μ.parts_sum] using
    perp_powerMultiset_complete R μ.parts (fun _ hj => μ.parts_pos hj) n

theorem perp_homogeneous_complete (R : Type*) [CommRing R] [Algebra ℚ R]
    {f : SymmetricFunction R} {d : ℕ} (hf : IsHomogeneous f d) (n : ℕ) :
    perp R f (complete R n) = if d ≤ n then oneAlphabet R f • complete R (n - d) else 0 := by
  classical
  have h := congrArg Subtype.val ((powerBasis R d).sum_repr (⟨f, hf⟩ : homogeneousSubmodule R d))
  simp only [Submodule.coe_sum, Submodule.coe_smul, powerBasis_eq_product] at h
  rw [← h]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    perp_powerProduct_complete, oneAlphabet_powerProduct, smul_eq_mul, mul_one]
  by_cases hdn : d ≤ n
  · simp only [ite_eq_left hdn]
    rw [Finset.sum_smul]
  · simp only [ite_eq_right hdn, smul_zero, Finset.sum_const_zero]

end LeanSF.SymmetricFunction
