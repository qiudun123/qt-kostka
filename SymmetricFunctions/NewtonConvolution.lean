module

public import SymmetricFunctions.PowerSum
public import SymmetricFunctions.SymmetricSeries
public import SymmetricFunctions.PowerSeriesEuler

/-! Integral Newton convolutions and their formal generating-series identities. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

@[simp] theorem powerSumAux_zero (R : Type*) [CommRing R] : powerSumAux R 0 = 0 := by
  rw [powerSumAux, ite_eq_left rfl]

theorem elementary_powerSum_convolution (R : Type*) [CommRing R] (n : ℕ) :
    (∑ a ∈ Finset.antidiagonal n, (-1) ^ a.1 * elementary R a.1 * powerSumAux R a.2) =
      (-1) ^ (n + 1) * n * elementary R n := by
  classical
  by_cases hn : n = 0
  · subst n
    simp
  · let term := fun a : ℕ × ℕ => (-1 : SymmetricFunction R) ^ a.1 * elementary R a.1 * powerSumAux R a.2
    have hrest : {a ∈ Finset.antidiagonal n | ¬ a.1 ∈ Set.Ioo 0 n} = {(0, n), (n, 0)} := by
      ext a
      rcases a with ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      omega
    have hne : (0, n) ≠ (n, 0) := by
      intro h
      have hzero : (0 : ℕ) = n := congrArg Prod.fst h
      exact hn hzero.symm
    change (∑ a ∈ Finset.antidiagonal n, term a) = _
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal n) (fun a => a.1 ∈ Set.Ioo 0 n), hrest]
    change (∑ a ∈ powerSumTerms n, term a) + (∑ a ∈ {(0, n), (n, 0)}, term a) = _
    simp only [Finset.sum_pair hne, term, pow_zero, elementary_zero, one_mul,
      powerSumAux_zero, mul_zero, add_zero]
    rw [powerSumAux_pos R (Nat.pos_of_ne_zero hn)]
    rw [Finset.sum_coe_sort (s := powerSumTerms n) (f := term)]
    ring

/-- The zero coefficient is auxiliary zero, not the usual finite p_0. -/
noncomputable def powerSumSeries (R : Type*) [CommRing R] : PowerSeries (SymmetricFunction R) :=
  PowerSeries.mk (powerSumAux R)

theorem elementarySeries_powerSumSeries (R : Type*) [CommRing R] :
    PowerSeries.rescale (-1) (elementarySeries R) * powerSumSeries R =
      -PowerSeriesEuler.euler (PowerSeries.rescale (-1) (elementarySeries R)) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_rescale, elementarySeries, powerSumSeries,
    PowerSeries.coeff_mk, map_neg, PowerSeriesEuler.coeff_euler]
  rw [elementary_powerSum_convolution]
  simp only [pow_succ]
  ring

theorem euler_completeSeries (R : Type*) [CommRing R] :
    PowerSeriesEuler.euler (completeSeries R) = completeSeries R * powerSumSeries R := by
  let e := PowerSeries.rescale (-1) (elementarySeries R)
  let h := completeSeries R
  have heh : e * h = 1 := elementarySeries_completeSeries R
  have hhe : h * e = 1 := by rw [mul_comm]; exact heh
  have he : PowerSeriesEuler.euler e = -(e * powerSumSeries R) := by
    rw [elementarySeries_powerSumSeries, neg_neg]
  have hd := congrArg PowerSeriesEuler.euler heh
  rw [PowerSeriesEuler.euler_mul, PowerSeriesEuler.euler_one] at hd
  have hc : e * PowerSeriesEuler.euler h = e * (h * powerSumSeries R) := by
    apply eq_of_sub_eq_zero
    calc
      e * PowerSeriesEuler.euler h - e * (h * powerSumSeries R) =
          PowerSeriesEuler.euler e * h + e * PowerSeriesEuler.euler h := by rw [he]; ring
      _ = 0 := hd
  have hh := congrArg (fun f => h * f) hc
  simpa only [← mul_assoc, hhe, one_mul] using hh

theorem complete_powerSum_convolution (R : Type*) [CommRing R] (n : ℕ) :
    (n : SymmetricFunction R) * complete R n =
      ∑ a ∈ Finset.antidiagonal n, complete R a.1 * powerSumAux R a.2 := by
  have h := congrArg (PowerSeries.coeff n) (euler_completeSeries R)
  simpa only [PowerSeriesEuler.coeff_euler, PowerSeries.coeff_mul,
    completeSeries, powerSumSeries, PowerSeries.coeff_mk] using h

end LeanSF.SymmetricFunction
