module

public import SymmetricFunctions.PowerSeriesFiniteKernel
public import Mathlib.Algebra.Order.Antidiag.Finsupp

/-! Exact finite-distribution expansion and every polynomial coefficient of the actual finite generating kernel. -/

@[expose] public section

namespace LeanSF.PowerSeriesFactor

open Finset Finset.HasAntidiagonal

variable {A ι : Type*} [CommRing A]

theorem sum_single_of_support_subset (d : ι →₀ ℕ) (s : Finset ι) (hs : d.support ⊆ s) :
    (∑ j ∈ s, Finsupp.single j (d j)) = d := by
  symm
  calc
    d = ∑ j ∈ d.support, Finsupp.single j (d j) := (Finsupp.sum_single d).symm
    _ = ∑ j ∈ s, Finsupp.single j (d j) := by
      apply Finset.sum_subset hs
      intro j _ hj
      have hz : d j = 0 := by simpa using hj
      simp only [hz, Finsupp.single_zero]

theorem finiteKernel_summand (F : PowerSeries A) (s : Finset ι) (d : ι →₀ ℕ) (hs : d.support ⊆ s) :
    (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial ι A) ^ d j * MvPolynomial.C (PowerSeries.coeff (d j) F)) =
      MvPolynomial.monomial d (∏ j ∈ s, PowerSeries.coeff (d j) F) := by
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial,
    add_zero, one_mul]
  rw [← MvPolynomial.monomial_sum_prod, sum_single_of_support_subset d s hs]

variable [DecidableEq ι]

theorem finiteKernel_coeff_expansion (F : PowerSeries A) (s : Finset ι) (n : ℕ) :
    PowerSeries.coeff n (finiteKernel F s) =
      ∑ d ∈ finsuppAntidiag s n, MvPolynomial.monomial d (∏ j ∈ s, PowerSeries.coeff (d j) F) := by
  rw [finiteKernel, PowerSeries.coeff_prod]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_map]
  exact finiteKernel_summand F s d (mem_finsuppAntidiag.mp hd).2

theorem finiteKernel_coeff_coeff (F : PowerSeries A) (s : Finset ι) (n : ℕ) (d : ι →₀ ℕ) :
    (PowerSeries.coeff n (finiteKernel F s)).coeff d =
      if d ∈ finsuppAntidiag s n then ∏ j ∈ s, PowerSeries.coeff (d j) F else 0 := by
  classical
  rw [finiteKernel_coeff_expansion, MvPolynomial.coeff_sum]
  by_cases hd : d ∈ finsuppAntidiag s n
  · rw [ite_eq_left hd, Finset.sum_eq_single d]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro e _ he
      rw [MvPolynomial.coeff_monomial, ite_eq_right he]
    · intro hn
      exact (hn hd).elim
  · rw [ite_eq_right hd]
    apply Finset.sum_eq_zero
    intro e he
    have hne : e ≠ d := by intro h; subst e; exact hd he
    rw [MvPolynomial.coeff_monomial, ite_eq_right hne]

end LeanSF.PowerSeriesFactor
