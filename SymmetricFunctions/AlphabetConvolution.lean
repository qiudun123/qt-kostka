module

public import SymmetricFunctions.AlphabetSeries
public import Mathlib.Algebra.BigOperators.Fin

/-! Finite-alphabet complete/elementary convolution after omitting one letter. -/

@[expose] public section

namespace LeanSF

theorem powerSeries_coeff_mul_eq_sum_fin {R : Type*} [CommRing R]
    (P Q : PowerSeries R) (N r : ℕ)
    (hP : ∀ k, N ≤ k → PowerSeries.coeff k P = 0) :
    PowerSeries.coeff r (P * Q) =
      ∑ k : Fin N, PowerSeries.coeff k P *
        (if (k : ℕ) ≤ r then PowerSeries.coeff (r - k) Q else 0) := by
  classical
  let g : ℕ → R := fun k => PowerSeries.coeff k P *
    (if k ≤ r then PowerSeries.coeff (r - k) Q else 0)
  have hb : PowerSeries.coeff r (P * Q) = ∑ k ∈ Finset.range (r + 1), g k := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    simp only [g, ite_eq_left (Nat.le_of_lt_succ hk)]
  rw [hb]
  change (∑ k ∈ Finset.range (r + 1), g k) = ∑ k : Fin N, g (k : ℕ)
  rw [Fin.sum_univ_eq_sum_range]
  change (∑ k ∈ Finset.range (r + 1), g k) = ∑ k ∈ Finset.range N, g k
  rcases le_total N (r + 1) with h | h
  · symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    have hNk : N ≤ k := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hk)
    simp only [g, hP k hNk, zero_mul]
  · apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    have hrk : ¬k ≤ r := by
      simp only [Finset.mem_range] at hk
      omega
    simp only [g, ite_eq_right hrk, mul_zero]

namespace AlphabetSeries

noncomputable def completeSumInt {N : ℕ} {R : Type*} [CommRing R]
    (a : Fin N → R) (k : ℤ) : R :=
  if 0 ≤ k then completeSum a k.toNat else 0

@[simp] theorem completeSumInt_natCast {N : ℕ} {R : Type*} [CommRing R]
    (a : Fin N → R) (k : ℕ) : completeSumInt a k = completeSum a k := by
  simp [completeSumInt]

theorem completeSumInt_of_neg {N : ℕ} {R : Type*} [CommRing R]
    (a : Fin N → R) {k : ℤ} (hk : k < 0) : completeSumInt a k = 0 :=
  ite_eq_right (not_le.mpr hk)

theorem completeSumInt_sub_nat {N : ℕ} {R : Type*} [CommRing R]
    (a : Fin N → R) (r k : ℕ) :
    completeSumInt a ((r : ℤ) - k) = if k ≤ r then completeSum a (r - k) else 0 := by
  by_cases hk : k ≤ r
  · rw [← Int.ofNat_sub hk, completeSumInt_natCast, ite_eq_left hk]
  · rw [completeSumInt_of_neg a (by omega), ite_eq_right hk]

noncomputable def eraseElementary {N : ℕ} {R : Type*} [CommRing R]
    (a : Fin N → R) (j : Fin N) : PowerSeries R :=
  elementary ((Finset.univ.erase j).val.map a)

theorem elementary_eq_factor_erase {N : ℕ} {R : Type*} [CommRing R]
    (a : Fin N → R) (j : Fin N) :
    elementary (Finset.univ.val.map a) =
      (1 - PowerSeries.C (a j) * PowerSeries.X) * eraseElementary a j := by
  classical
  simp only [eraseElementary, elementary_eq_prod, Multiset.map_map,
    ← Finset.prod_eq_multiset_prod, Function.comp_def]
  exact (Finset.mul_prod_erase Finset.univ
    (fun i => 1 - PowerSeries.C (a i) * PowerSeries.X) (Finset.mem_univ j)).symm

theorem coeff_eraseElementary_mul_complete {N : ℕ} {R : Type*} [CommRing R]
    (a : Fin N → R) (j : Fin N) (r : ℕ) :
    PowerSeries.coeff r (eraseElementary a j * complete a) = a j ^ r := by
  have h : (1 - PowerSeries.C (a j) * PowerSeries.X) *
      (eraseElementary a j * complete a) = 1 := by
    rw [← mul_assoc, ← elementary_eq_factor_erase, elementary_complete]
  induction r with
  | zero =>
    have hz := congrArg (PowerSeries.coeff 0) h
    simpa only [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, PowerSeries.coeff_zero_one,
      pow_zero] using hz
  | succ r ih =>
    have hs := congrArg (PowerSeries.coeff (r + 1)) h
    simp only [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, Nat.succ_ne_zero,
      ite_false] at hs
    rw [sub_eq_zero, ih] at hs
    exact hs.trans (by rw [pow_succ, mul_comm])

theorem coeff_eraseElementary_eq_zero {N : ℕ} {R : Type*} [CommRing R]
    (a : Fin N → R) (j : Fin N) (k : ℕ) (hk : N ≤ k) :
    PowerSeries.coeff k (eraseElementary a j) = 0 := by
  classical
  have hc : ((Finset.univ.erase j).val.map a).card = N - 1 := by
    simp
  have he : ((Finset.univ.erase j).val.map a).esymm k = 0 :=
    Multiset.esymm_of_card_lt (by rw [hc]; have hj := j.isLt; omega)
  simp only [eraseElementary, elementary, PowerSeries.coeff_mk, he, mul_zero]

theorem erase_elementary_complete_convolution {N : ℕ} {R : Type*} [CommRing R]
    (a : Fin N → R) (j : Fin N) (r : ℕ) :
    (∑ k : Fin N, ((-1 : R) ^ (k : ℕ) *
      ((Finset.univ.erase j).val.map a).esymm k) *
      (if (k : ℕ) ≤ r then completeSum a (r - k) else 0)) = a j ^ r := by
  have h := powerSeries_coeff_mul_eq_sum_fin (eraseElementary a j) (complete a) N r
    (coeff_eraseElementary_eq_zero a j)
  rw [coeff_eraseElementary_mul_complete] at h
  simpa only [eraseElementary, elementary, complete, PowerSeries.coeff_mk] using h.symm

theorem erase_elementary_completeInt_convolution {N : ℕ} {R : Type*} [CommRing R]
    (a : Fin N → R) (j : Fin N) (r : ℕ) :
    (∑ k : Fin N, ((-1 : R) ^ (k : ℕ) *
      ((Finset.univ.erase j).val.map a).esymm k) * completeSumInt a ((r : ℤ) - k)) =
      a j ^ r := by
  simp only [completeSumInt_sub_nat]
  exact erase_elementary_complete_convolution a j r

end AlphabetSeries
end LeanSF
