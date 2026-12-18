module

public import Papers.QtKostka.ColorField

/-!
# Arithmetic in the proof of Lemma 3.1

Retain the displayed product, the individual residues modulo nine
and the exact exponent of three, including the empty product.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Polynomial

variable {n : ℕ} {lam : Nat.Partition n}

/-- Every divisor below a positive power of three divides the preceding power. -/
theorem proper_three_divisor {a d : ℕ} (hd : d ∣ 3 ^ (a+1)) (hlt : d < 3 ^ (a+1)) :
    ∃ k ≤ a, d = 3 ^ k ∧ d ∣ 3 ^ a := by
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have hk := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hlt
  exact ⟨k,Nat.le_of_lt_succ hk,rfl,pow_dvd_pow _ (Nat.le_of_lt_succ hk)⟩

/-- The factor introduced by one further cubing. -/
def cubicFactor (j : ℕ) : ℕ := 1 + 4 ^ (3 ^ j) + 4 ^ (2 * 3 ^ j)

/-- The factorization of four to a power of three minus one. -/
theorem four_product (k : ℕ) :
    4 ^ (3 ^ k) - 1 = 3 * ∏ j ∈ Finset.range k, cubicFactor j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ,← mul_assoc,← ih,cubicFactor,pow_succ,pow_mul,
      mul_comm 2 (3 ^ k),pow_mul]
    have hy : 0 < 4 ^ (3 ^ k) := by positivity
    generalize 4 ^ (3 ^ k) = y at *
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
    rw [Nat.succ_sub_one]
    have he : (t+1)^3 = t * (1 + (t+1) + (t+1)^2) + 1 := by ring
    rw [he,Nat.add_sub_cancel]

/-- The intermediate power is congruent to one modulo three. -/
theorem four_mod_three (j : ℕ) : 4 ^ (3 ^ j) ≡ 1 [MOD 3] := by
  simpa only [one_pow] using (show 4 ≡ 1 [MOD 3] by decide).pow (3 ^ j)

/-- The elementary square identity and the stronger residue for each factor. -/
theorem cubicFactor_residue (j : ℕ) :
    cubicFactor j = (4 ^ (3 ^ j) - 1)^2 + 3 * 4 ^ (3 ^ j) ∧
      cubicFactor j ≡ 3 [MOD 9] := by
  have h := four_mod_three j
  have hy : 0 < 4 ^ (3 ^ j) := by positivity
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hy).mp h.symm
  have he : 4 ^ (3 ^ j) = 3*t + 1 := by omega
  rw [cubicFactor,mul_comm 2 (3 ^ j),pow_mul,he,Nat.add_sub_cancel]
  constructor
  · ring
  · rw [show 1 + (3*t+1) + (3*t+1)^2 = 9*(t^2+t) + 3 by ring]
    exact Nat.modulus_mul_add_modEq_iff.mpr (Nat.ModEq.refl _)

/-- Congruence to one for an arbitrary modulus in the sequence. -/
theorem four_congr_iff (k a : ℕ) :
    4 ^ (3 ^ k) ≡ 1 [MOD 3 ^ (a+1)] ↔ a ≤ k := by
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    ← orderOf_dvd_iff_pow_eq_one,orderOf_four_mod_three_pow,
    Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)]

/-- Exact divisibility, stated without a convention for a valuation at zero. -/
theorem four_exact_power (k : ℕ) :
    3 ^ (k+1) ∣ 4 ^ (3 ^ k) - 1 ∧ ¬3 ^ (k+2) ∣ 4 ^ (3 ^ k) - 1 := by
  have hy : 1 ≤ 4 ^ (3 ^ k) := Nat.succ_le_iff.mpr (by positivity)
  constructor
  · exact (Nat.modEq_iff_dvd' hy).mp ((four_congr_iff k k).mpr le_rfl).symm
  · intro h
    exact (Nat.not_succ_le_self k) ((four_congr_iff k (k+1)).mp
      ((Nat.modEq_iff_dvd' hy).mpr h).symm)

/-- All powers of two congruent to one are even, with half-exponent divisible by h. -/
theorem two_congr_iff (m a : ℕ) :
    2 ^ m ≡ 1 [MOD 3 ^ (a+1)] ↔ ∃ r, m = 2*r ∧ 3 ^ a ∣ r := by
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    ← orderOf_dvd_iff_pow_eq_one,orderOf_two_mod_three_pow]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,mul_assoc _ _ _,dvd_mul_right _ _⟩
  · rintro ⟨r,rfl,hr⟩
    exact Nat.mul_dvd_mul_left 2 hr

end LeanSF.QtKostka
