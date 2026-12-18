module

public import SymmetricFunctions.AddScaledAlphabet
public import SymmetricFunctions.PolynomialCoefficientContract

/-! Actual integer modes of the elementary vertex operator, defined by finite polynomial contraction. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def signedElementaryInt (R : Type*) [CommRing R] (k : ℤ) : SymmetricFunction R :=
  if 0 ≤ k then (-1 : R) ^ k.toNat • elementary R k.toNat else 0

@[simp] theorem signedElementaryInt_natCast (R : Type*) [CommRing R] (r : ℕ) :
    signedElementaryInt R r = (-1 : R) ^ r • elementary R r := by
  simp [signedElementaryInt]

theorem signedElementaryInt_of_neg (R : Type*) [CommRing R] {k : ℤ} (hk : k < 0) :
    signedElementaryInt R k = 0 := ite_eq_right (not_le.mpr hk)

theorem signedElementaryInt_isHomogeneous (R : Type*) [CommRing R] (k : ℤ) :
    IsHomogeneous (signedElementaryInt R k) k.toNat := by
  by_cases hk : 0 ≤ k
  · rw [signedElementaryInt, ite_eq_left hk]
    exact (homogeneousSubmodule R k.toNat).smul_mem _ (elementary_isHomogeneous R k.toNat)
  · rw [signedElementaryInt_of_neg R (not_le.mp hk)]
    exact MvPolynomial.isWeightedHomogeneous_zero R Nat.succ _

noncomputable def vertexOperator (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (k : ℤ) : SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  (polynomialCoefficientContract R (SymmetricFunction R)
    (fun r => signedElementaryInt R (k + r))).comp (addScaledAlphabet R a).toLinearMap

theorem vertexOperator_apply (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (k : ℤ) (f : SymmetricFunction R) :
    vertexOperator R a k f = polynomialCoefficientContract R (SymmetricFunction R)
      (fun r => signedElementaryInt R (k + r)) (addScaledAlphabet R a f) := rfl

theorem vertexOperator_eq_sum (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (k : ℤ) (f : SymmetricFunction R) :
    vertexOperator R a k f = ∑ r ∈ (addScaledAlphabet R a f).support,
      signedElementaryInt R (k + r) * (addScaledAlphabet R a f).coeff r := rfl

theorem vertexOperator_eq_sum_range (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (k : ℤ) {f : SymmetricFunction R} {n : ℕ}
    (hf : IsHomogeneous f n) :
    vertexOperator R a k f = ∑ r ∈ Finset.range (n + 1),
      signedElementaryInt R (k + r) * (addScaledAlphabet R a f).coeff r :=
  polynomialCoefficientContract_eq_sum_range R (SymmetricFunction R) _ _ n
    (fun r hr => coeff_addScaledAlphabet_eq_zero_of_degree_lt R a hf r hr)

theorem vertexOperator_one (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (k : ℤ) : vertexOperator R a k 1 = signedElementaryInt R k := by
  rw [vertexOperator_apply, map_one, polynomialCoefficientContract_one, Nat.cast_zero, add_zero]

theorem vertexOperator_eq_zero_of_degree_lt (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (k : ℤ) {f : SymmetricFunction R} {n : ℕ}
    (hf : IsHomogeneous f n) (hnk : (n : ℤ) + k < 0) : vertexOperator R a k f = 0 := by
  rw [vertexOperator_eq_sum_range R a k hf]
  apply Finset.sum_eq_zero
  intro r hr
  have hrn : r ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  rw [signedElementaryInt_of_neg R (by omega), zero_mul]

theorem vertexOperator_isHomogeneous (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (k : ℤ) {f : SymmetricFunction R} {n : ℕ}
    (hf : IsHomogeneous f n) :
    IsHomogeneous (vertexOperator R a k f) ((n : ℤ) + k).toNat := by
  rw [vertexOperator_eq_sum_range R a k hf]
  apply (homogeneousSubmodule R ((n : ℤ) + k).toNat).sum_mem
  intro r hr
  have hrn : r ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  by_cases hk : 0 ≤ k + r
  · have hm := (signedElementaryInt_isHomogeneous R (k + r)).mul
      (coeff_addScaledAlphabet_isHomogeneous R a hf r)
    have hd : (k + r).toNat + (n - r) = ((n : ℤ) + k).toNat := by
      have hh := Int.toNat_of_nonneg hk
      omega
    change MvPolynomial.IsWeightedHomogeneous Nat.succ
      (signedElementaryInt R (k + r) * (addScaledAlphabet R a f).coeff r) ((n : ℤ) + k).toNat
    simpa only [hd] using hm
  · rw [signedElementaryInt_of_neg R (not_le.mp hk), zero_mul]
    exact MvPolynomial.isWeightedHomogeneous_zero R Nat.succ _

end LeanSF.SymmetricFunction
