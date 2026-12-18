module

public import SymmetricFunctions.CompleteAlternant
public import SymmetricFunctions.FiniteKernelPartialFractions
public import Mathlib.LinearAlgebra.Lagrange

/-! Actual staircase determinant replacements follow from Lagrange column interpolation, with the reciprocal finite-difference weight computed exactly. -/

@[expose] public section

namespace LeanSF.AlphabetSeries

theorem lagrange_power_interpolation {K : Type*} [Field K] {N : ℕ}
    (u : Fin N → K) (hu : Function.Injective u) (x : K) (k : ℕ) (hk : k < N) :
    (∑ j : Fin N, (Lagrange.basis Finset.univ u j).eval x * u j ^ k) = x ^ k := by
  have hd : (Polynomial.X ^ k : Polynomial K).degree < (Finset.univ : Finset (Fin N)).card := by
    simpa only [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin, Nat.cast_lt] using hk
  have h := congrArg (fun p : Polynomial K => p.eval x)
    (Lagrange.eq_interpolate (s := Finset.univ) (v := u) hu.injOn hd)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at h
  simpa only [mul_comm] using h.symm

theorem staircaseDet_update {K : Type*} [Field K] {N : ℕ}
    (u : Fin N → K) (hu : Function.Injective u) (i : Fin N) (x : K) :
    (powerAlternantMatrix (Function.update u i x) (fun j : Fin N => (j.rev : ℕ))).det =
      (Lagrange.basis Finset.univ u i).eval x *
        (powerAlternantMatrix u (fun j : Fin N => (j.rev : ℕ))).det := by
  classical
  have hm : powerAlternantMatrix (Function.update u i x) (fun j : Fin N => (j.rev : ℕ)) =
      (powerAlternantMatrix u (fun j : Fin N => (j.rev : ℕ))).updateCol i
        (fun j => x ^ (j.rev : ℕ)) := by
    ext j k
    by_cases hk : k = i
    · subst k
      simp only [powerAlternantMatrix, Function.update_self, Matrix.updateCol_self]
    · simp only [powerAlternantMatrix, Function.update_of_ne hk, Matrix.updateCol_ne hk]
  have hv : (fun j : Fin N => x ^ (j.rev : ℕ)) =
      (fun j => ∑ k : Fin N, (Lagrange.basis Finset.univ u k).eval x * u k ^ (j.rev : ℕ)) := by
    funext j
    exact (lagrange_power_interpolation u hu x (j.rev : ℕ) j.rev.isLt).symm
  rw [hm, hv]
  exact Matrix.det_updateCol_sum (powerAlternantMatrix u (fun j : Fin N => (j.rev : ℕ))) i
    (fun k => (Lagrange.basis Finset.univ u k).eval x)

theorem eval_lagrange_basis_prod {K ι : Type*} [Field K] [DecidableEq ι]
    (s : Finset ι) (u : ι → K) (i : ι) (x : K) :
    (Lagrange.basis s u i).eval x = ∏ j ∈ s.erase i, (x - u j) / (u i - u j) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, div_eq_mul_inv]
  apply Finset.prod_congr rfl
  intro j _
  exact mul_comm _ _

end LeanSF.AlphabetSeries

namespace LeanSF.FiniteKernel

theorem differenceWeight_eq_scaled_lagrange {K ι : Type*} [Field K] [DecidableEq ι]
    (s : Finset ι) (u : ι → K) (i : ι) (hi : i ∈ s) (a b : K) (hab : a * b = 1) :
    differenceWeight s u b i = b ^ (s.card - 1) * (Lagrange.basis s u i).eval (a * u i) := by
  have hba : b * a = 1 := (mul_comm b a).trans hab
  rw [differenceWeight, AlphabetSeries.eval_lagrange_basis_prod]
  have hf (j : ι) : (u i - b * u j) / (u i - u j) =
      b * ((a * u i - u j) / (u i - u j)) := by
    rw [← mul_div_assoc]
    congr 1
    calc
      u i - b * u j = (b * a) * u i - b * u j := by rw [hba, one_mul]
      _ = b * (a * u i - u j) := by ring
  simp_rw [hf]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hi]

theorem differenceWeight_mul_staircaseDet {K : Type*} [Field K] {N : ℕ}
    (u : Fin N → K) (hu : Function.Injective u) (i : Fin N) (a b : K) (hab : a * b = 1) :
    differenceWeight Finset.univ u b i *
        (AlphabetSeries.powerAlternantMatrix u (fun j : Fin N => (j.rev : ℕ))).det =
      b ^ (N - 1) * (AlphabetSeries.powerAlternantMatrix (Function.update u i (a * u i))
        (fun j : Fin N => (j.rev : ℕ))).det := by
  rw [differenceWeight_eq_scaled_lagrange Finset.univ u i (Finset.mem_univ i) a b hab,
    AlphabetSeries.staircaseDet_update u hu i (a * u i), Finset.card_univ, Fintype.card_fin,
    mul_assoc]

end LeanSF.FiniteKernel
