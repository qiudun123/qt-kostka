module

public import Papers.QtKostka.ColorRoots
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Frobenius orbits of roots of the color polynomial

The first return time is the degree of the minimal polynomial.
Keep the intermediate divisibility tests of the manuscript.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Polynomial

variable {n : ℕ} {lam : Nat.Partition n} {L : Type*} [Field L] [Algebra (ZMod 2) L] {x : L}

/-- Evaluation of a binary polynomial commutes with any Frobenius iterate. -/
theorem binary_frobenius (x : L) (p : (ZMod 2)[X]) (i : ℕ) :
    aeval (x ^ (2 ^ i)) p = (aeval x p) ^ (2 ^ i) := by
  let _ : CharP L 2 := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 2) L) 2 (by decide)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,add_pow_char_pow]
  | monomial n a =>
    have h : a = 0 ∨ a = 1 := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a
    rcases h with rfl | rfl
    · simp [zero_pow (by positivity : 2 ^ i ≠ (0 : ℕ))]
    · rw [← C_mul_X_pow_eq_monomial]
      simp only [map_one,one_mul,map_pow,aeval_X]
      exact pow_right_comm _ _ _

/-- The conjugates all annihilate the minimal polynomial, at every iterate. -/
theorem color_minpoly_frobenius (hx : aeval x (colorPolynomial n) = 0) (i : ℕ) :
    aeval (x ^ (2 ^ i)) (minpoly (ZMod 2) x) = 0 := by
  rw [binary_frobenius,← color_minpoly hx,hx,zero_pow (by positivity : 2 ^ i ≠ (0 : ℕ))]

/-- First compare the exponents modulo the full order. -/
theorem color_power_comparison (hx : aeval x (colorPolynomial n) = 0) {i j : ℕ} (h : i ≤ j) :
    x ^ (2 ^ i) = x ^ (2 ^ j) ↔ colorModulus n ∣ 2 ^ i * (2 ^ (j-i) - 1) := by
  have hf : IsOfFinOrder x := orderOf_pos_iff.mp (by
    rw [color_root_order hx,colorModulus]
    positivity)
  have hj : 2 ^ j = 2 ^ i * 2 ^ (j-i) := by rw [← pow_add,Nat.add_sub_of_le h]
  rw [hf.pow_eq_pow_iff_modEq,color_root_order hx,
    Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by decide : 0 < 2) h),hj,
    Nat.mul_sub_left_distrib,mul_one]

/-- The initial factor can be canceled because the order is odd. -/
theorem color_power_cancel (n i r : ℕ) :
    colorModulus n ∣ 2 ^ i * (2 ^ r - 1) ↔ 2 ^ r ≡ 1 [MOD colorModulus n] := by
  have hc : Nat.Coprime (colorModulus n) (2 ^ i) :=
    Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)
  have hp : 1 ≤ 2 ^ r := Nat.succ_le_iff.mpr (by positivity)
  rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' hp]
  exact ⟨hc.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩

/-- Exact congruence criterion for returning to a conjugate. -/
theorem color_power_period (n r : ℕ) :
    2 ^ r ≡ 1 [MOD colorModulus n] ↔ 2 * colorBlock n ∣ r := by
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    ← orderOf_dvd_iff_pow_eq_one,colorModulus,orderOf_two_mod_three_pow,colorBlock]

/-- Two conjugates with ordered indices agree precisely at multiples of twice h. -/
theorem color_frobenius_period (hx : aeval x (colorPolynomial n) = 0)
    {i j : ℕ} (h : i ≤ j) :
    x ^ (2 ^ i) = x ^ (2 ^ j) ↔ 2 * colorBlock n ∣ j - i := by
  rw [color_power_comparison hx h,color_power_cancel,color_power_period]

/-- The first twice h conjugates are pairwise distinct. -/
theorem color_frobenius_injective (hx : aeval x (colorPolynomial n) = 0) :
    Function.Injective (fun i : Fin (2 * colorBlock n) => x ^ (2 ^ i.val)) := by
  have hl {i j : Fin (2 * colorBlock n)} (h : i < j)
      (he : x ^ (2 ^ i.val) = x ^ (2 ^ j.val)) : False := by
    have hd := (color_frobenius_period hx (Fin.le_def.mp h.le)).mp he
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt (Fin.lt_def.mp h)) hd
    omega
  intro i j he
  rcases lt_trichotomy i j with h | rfl | h
  · exact (hl h he).elim
  · rfl
  · exact (hl h he.symm).elim

end LeanSF.QtKostka
