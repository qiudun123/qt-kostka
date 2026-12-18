module

public import SymmetricFunctions.PiConjugateModeTheta
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

/-! Finite convolution of actual divided elementary multiplication with every mode. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem divideM_elementary_mul_macdonaldD (a : ℕ) (r : ℤ) (f : Symmetric) :
    divideM (elementary RationalFunction a) * macdonaldD r f =
      ∑ h ∈ Finset.range (a + 1), (-1 : RationalFunction) ^ h •
        macdonaldD (r + (h : ℤ)) (divideM (elementary RationalFunction (a - h)) * f) := by
  let : AddCommGroup Symmetric := inferInstance
  induction a generalizing r with
  | zero =>
    simp only [Nat.zero_add, elementary_zero, map_one, one_mul, Finset.sum_range_one,
      pow_zero, one_smul, Nat.cast_zero, add_zero, Nat.zero_sub]
  | succ a ih =>
    have hc := macdonaldD_mul_divideM_elementary_succ r a f
    have hstep : divideM (elementary RationalFunction (a + 1)) * macdonaldD r f =
        macdonaldD r (divideM (elementary RationalFunction (a + 1)) * f) -
          divideM (elementary RationalFunction a) * macdonaldD (r + 1) f := by
      rw [← hc]
      abel
    rw [hstep, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, one_smul, Nat.cast_zero, add_zero, Nat.sub_zero]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    conv_rhs => rw [add_comm]
    apply congrArg (fun V : Symmetric =>
      macdonaldD r (divideM (elementary RationalFunction (a + 1)) * f) + V)
    apply Finset.sum_congr rfl
    intro h _
    simp only [pow_succ, mul_neg_one, neg_smul, Nat.add_sub_add_right]
    rw [show r + 1 + (h : ℤ) = r + ((h + 1 : ℕ) : ℤ) by omega]

theorem divideM_elementary_convolution_commuting_D1
    (A : ℕ → Module.End RationalFunction Symmetric)
    (hA : ∀ (i : ℕ) (f : Symmetric), A i (macdonaldD 1 f) = macdonaldD 1 (A i f))
    (k : ℕ) (f : Symmetric) :
    (∑ i ∈ Finset.range (k + 1), (-1 : RationalFunction) ^ i •
      (divideM (elementary RationalFunction (k - i)) * A i (macdonaldD 1 f))) =
      ∑ h ∈ Finset.range (k + 1), (-1 : RationalFunction) ^ h •
        macdonaldD ((h : ℤ) + 1)
          (∑ i ∈ Finset.range (k - h + 1), (-1 : RationalFunction) ^ i •
            (divideM (elementary RationalFunction (k - h - i)) * A i f)) := by
  let : AddCommGroup Symmetric := inferInstance
  have hpad (g : ℕ → Symmetric) (i : ℕ) (hi : i ≤ k) :
      (∑ h ∈ Finset.range (k - i + 1), g h) =
        ∑ h ∈ Finset.range (k + 1), if i + h ≤ k then g h else 0 := by
    calc
      _ = ∑ h ∈ Finset.range (k - i + 1), if i + h ≤ k then g h else 0 := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [ite_eq_left (by have := Finset.mem_range.mp hh; omega)]
      _ = _ := Finset.sum_subset (Finset.range_mono (by omega)) (by
        intro h hh hn
        rw [ite_eq_right (by
          have hh' := Finset.mem_range.mp hh
          have hn' : ¬ h < k - i + 1 := by simpa only [Finset.mem_range] using hn
          omega)])
  have htri (g : ℕ → ℕ → Symmetric) :
      (∑ i ∈ Finset.range (k + 1), ∑ h ∈ Finset.range (k - i + 1), g i h) =
        ∑ h ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - h + 1), g i h := by
    calc
      _ = ∑ i ∈ Finset.range (k + 1), ∑ h ∈ Finset.range (k + 1),
          if i + h ≤ k then g i h else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hpad (g i) i (by have := Finset.mem_range.mp hi; omega)
      _ = ∑ h ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1),
          if i + h ≤ k then g i h else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro h hh
        simpa only [Nat.add_comm] using
          (hpad (fun i => g i h) h (by have := Finset.mem_range.mp hh; omega)).symm
  calc
    _ = ∑ i ∈ Finset.range (k + 1), ∑ h ∈ Finset.range (k - i + 1),
        (-1 : RationalFunction) ^ i • ((-1 : RationalFunction) ^ h •
          macdonaldD (1 + (h : ℤ))
            (divideM (elementary RationalFunction (k - i - h)) * A i f)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hA, divideM_elementary_mul_macdonaldD, Finset.smul_sum]
    _ = ∑ h ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - h + 1),
        (-1 : RationalFunction) ^ i • ((-1 : RationalFunction) ^ h •
          macdonaldD (1 + (h : ℤ))
            (divideM (elementary RationalFunction (k - i - h)) * A i f)) := htri _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      rw [map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_comm,
        show 1 + (h : ℤ) = (h : ℤ) + 1 by omega,
        show k - i - h = k - h - i by omega]

end LeanSF.CoefficientField
