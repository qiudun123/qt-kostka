module

public import SymmetricFunctions.NewtonConvolution
public import SymmetricFunctions.GradedCoordinates
public import SymmetricFunctions.PowerExponentNorm
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Newton's complete-function recurrence in independent power-sum coordinates. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def completeInPowerCoordinates (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    MvPolynomial ℕ R := (powerSumAlgEquiv R).symm (complete R n)

@[simp] theorem completeInPowerCoordinates_zero (R : Type*) [CommRing R] [Algebra ℚ R] :
    completeInPowerCoordinates R 0 = 1 := by rw [completeInPowerCoordinates, complete_zero, map_one]

theorem completeInPowerCoordinates_isWeightedHomogeneous (R : Type*) [CommRing R] [Algebra ℚ R]
    (n : ℕ) : (completeInPowerCoordinates R n).IsWeightedHomogeneous Nat.succ n :=
  powerSumAlgEquiv_symm_isHomogeneous R (complete_isHomogeneous R n)

theorem powerSumAlgEquiv_symm_powerSumAux_succ (R : Type*) [CommRing R] [Algebra ℚ R] (i : ℕ) :
    (powerSumAlgEquiv R).symm (powerSumAux R (i + 1)) = MvPolynomial.X i := by
  have h := powerSumAlgEquiv_symm_powerSum R ⟨i + 1, Nat.succ_pos i⟩
  change (powerSumAlgEquiv R).symm (powerSumAux R (i + 1)) = MvPolynomial.X (i + 1 - 1) at h
  simpa only [Nat.add_sub_cancel] using h

theorem completeInPowerCoordinates_newton (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (n : R) • completeInPowerCoordinates R n =
      ∑ i ∈ Finset.range n, MvPolynomial.X i * completeInPowerCoordinates R (n - (i + 1)) := by
  have h := congrArg (powerSumAlgEquiv R).symm (complete_powerSum_convolution R n)
  simp only [map_mul, map_natCast, map_sum] at h
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  calc
    _ = ∑ a ∈ Finset.antidiagonal n, completeInPowerCoordinates R a.1 *
        (powerSumAlgEquiv R).symm (powerSumAux R a.2) := h
    _ = ∑ a ∈ Finset.antidiagonal n, completeInPowerCoordinates R a.2 *
        (powerSumAlgEquiv R).symm (powerSumAux R a.1) :=
      (Finset.Nat.sum_antidiagonal_swap (f := fun a => completeInPowerCoordinates R a.1 *
        (powerSumAlgEquiv R).symm (powerSumAux R a.2))).symm
    _ = ∑ k ∈ Finset.range (n + 1), (powerSumAlgEquiv R).symm (powerSumAux R k) *
        completeInPowerCoordinates R (n - k) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_congr rfl
      intro k _
      exact mul_comm _ _
    _ = ∑ i ∈ Finset.range n, (powerSumAlgEquiv R).symm (powerSumAux R (i + 1)) *
        completeInPowerCoordinates R (n - (i + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [powerSumAux_zero, map_zero, zero_mul, add_zero]
    _ = _ := by simp only [powerSumAlgEquiv_symm_powerSumAux_succ]

theorem completeInPowerCoordinates_coeff_newton (R : Type*) [CommRing R] [Algebra ℚ R]
    (n : ℕ) (s : ℕ →₀ ℕ) :
    (n : R) * (completeInPowerCoordinates R n).coeff s =
      ∑ i ∈ Finset.range n, if i ∈ s.support then
        (completeInPowerCoordinates R (n - (i + 1))).coeff (s - Finsupp.single i 1) else 0 := by
  have h := congrArg (fun f : MvPolynomial ℕ R => f.coeff s) (completeInPowerCoordinates_newton R n)
  simpa only [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_X_mul'] using h

theorem completeInPowerCoordinates_coeff_eq_zero (R : Type*) [CommRing R] [Algebra ℚ R]
    (n : ℕ) (s : ℕ →₀ ℕ) (hs : Finsupp.weight Nat.succ s ≠ n) :
    (completeInPowerCoordinates R n).coeff s = 0 := by
  by_contra h
  exact hs (completeInPowerCoordinates_isWeightedHomogeneous R n h)

end LeanSF.SymmetricFunction
