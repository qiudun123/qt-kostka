module

public import Papers.QtKostka.ColorField

/-!
# Incidence rows and the binary color field

A row is supplied with the list of placement colors for each column.
Indexing the list by positions retains multiplicities. Each position
contributes at two distinct colors, with the second read cyclically.
The last equivalence is in the polynomial ring itself.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Polynomial

/-- The block size is positive even at the empty extension. -/
theorem colorBlock_pos (n : ℕ) : 0 < colorBlock n :=
  pow_pos (by decide : 0 < 3) _

/-- The shift is smaller than one full circuit of the colors. -/
theorem colorBlock_lt (n : ℕ) : colorBlock n < colorModulus n := by
  rw [colorModulus_eq]
  have := colorBlock_pos n
  omega

/-- Representatives in the fixed order from zero to `M-1`. -/
abbrev Color (n : ℕ) := Fin (colorModulus n)

/-- The second color counted by a placement, with cyclic wraparound. -/
def shiftedColor {n : ℕ} (b : Color n) : Color n :=
  ⟨(b.val + colorBlock n) % colorModulus n, Nat.mod_lt _ ((colorBlock_pos n).trans
    (colorBlock_lt n))⟩

/-- The two hits of a single placement are at different rows. -/
theorem shiftedColor_ne {n : ℕ} (b : Color n) : shiftedColor b ≠ b := by
  intro he
  have e : (b.val + colorBlock n) % colorModulus n = b.val := congrArg Fin.val he
  have h := colorBlock_lt n
  have hp := colorBlock_pos n
  have hb := b.isLt
  by_cases lt : b.val + colorBlock n < colorModulus n
  · rw [Nat.mod_eq_of_lt lt] at e
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e
    omega

/-- The factor annihilating the field relation in the cyclic polynomial quotient. -/
theorem color_factorization (n : ℕ) :
    (1 + X ^ colorBlock n) * colorPolynomial n = X ^ colorModulus n - 1 := by
  rw [mul_comm, colorPolynomial_eq_cyclotomic, add_comm,
    show (X ^ colorBlock n + 1 : (ZMod 2)[X]) = X ^ colorBlock n - 1 by
      rw [sub_eq_add_neg, CharTwo.neg_eq]]
  exact cyclotomic_prime_pow_mul_X_pow_sub_one (ZMod 2) 3 _

/-- The factor by which we cancel in the polynomial ring is nonzero. -/
theorem color_factor_ne_zero (n : ℕ) : (1 + X ^ colorBlock n : (ZMod 2)[X]) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
  simp [coeff_X_pow, (colorBlock_pos n).ne] at hc

/-- Reduction modulo the cyclic relation forgets whole turns in the exponent. -/
theorem pow_mod_color {n : ℕ} {R : Type*} [Monoid R] (x : R) (hx : x ^ colorModulus n = 1)
    (a : ℕ) : x ^ (a % colorModulus n) = x ^ a := by
  calc
    _ = x ^ (a % colorModulus n) * (x ^ colorModulus n) ^ (a / colorModulus n) := by
      rw [hx, one_pow, mul_one]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

/-- Equality of two bounded representatives can be tested after cyclic reduction. -/
theorem cyclic_eq_iff {n : ℕ} (p q : (ZMod 2)[X])
    (hp : p.natDegree < colorModulus n) (hq : q.natDegree < colorModulus n) :
    p = q ↔ AdjoinRoot.mk (X ^ colorModulus n - 1) p =
      AdjoinRoot.mk (X ^ colorModulus n - 1) q := by
  refine ⟨congrArg _, fun h => sub_eq_zero.mp ?_⟩
  apply eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_mk.mp h)
  have hdeg : (X ^ colorModulus n - 1 : (ZMod 2)[X]).natDegree = colorModulus n := by
    simpa only [map_one] using
      (natDegree_X_pow_sub_C (n := colorModulus n) (r := (1 : ZMod 2)))
  rw [hdeg]
  exact (natDegree_sub_le p q).trans_lt (max_lt hp hq)

/-- A column contributes once for every placement hitting the given row.
The test is the inclusive disjunction of the two color conditions. -/
def incidenceCount {n : ℕ} (bs : List (Color n)) (c : Color n) : ℕ :=
  ∑ j : Fin bs.length, if c = bs.get j ∨ c = shiftedColor (bs.get j) then 1 else 0

/-- Polynomial for the two hits of a single placement. -/
theorem colorHit_sum {n : ℕ} (b : Color n) :
    (∑ c : Color n, C (((if c = b ∨ c = shiftedColor b then 1 else 0 : ℕ) : ZMod 2)) *
        X ^ c.val) = X ^ b.val + X ^ (shiftedColor b).val := by
  have h (c : Color n) :
      C (((if c = b ∨ c = shiftedColor b then 1 else 0 : ℕ) : ZMod 2)) * X ^ c.val =
        (if c = b then X ^ c.val else 0) + (if c = shiftedColor b then X ^ c.val else 0) := by
    by_cases hc : c = b
    · subst c
      simp [(shiftedColor_ne b).symm]
    · by_cases hs : c = shiftedColor b <;> simp [hs, hc, shiftedColor_ne]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable {ι : Type*} {n : ℕ}

/-- Polynomial over the binary field whose coefficients are the row sums. -/
noncomputable def rowPolynomial (s : Finset ι) (bs : ι → List (Color n)) : (ZMod 2)[X] :=
  ∑ c : Color n, C ((∑ i ∈ s, incidenceCount (bs i) c : ℕ) : ZMod 2) * X ^ c.val

/-- Placement values before the two cyclic hits are taken. -/
noncomputable def placementPolynomial (s : Finset ι) (bs : ι → List (Color n)) : (ZMod 2)[X] :=
  ∑ i ∈ s, ∑ j : Fin (bs i).length, X ^ ((bs i).get j).val

/-- The value in the color field, each placement counted exactly once. -/
noncomputable def colorValue (s : Finset ι) (bs : ι → List (Color n)) : ColorField n :=
  ∑ i ∈ s, ∑ j : Fin (bs i).length, tau n ^ ((bs i).get j).val

/-- Expanding the row counts by individual placements retains repeated colors. -/
theorem rowPolynomial_eq_hits (s : Finset ι) (bs : ι → List (Color n)) :
    rowPolynomial s bs =
      ∑ i ∈ s, ∑ j : Fin (bs i).length,
        (X ^ ((bs i).get j).val + X ^ (shiftedColor ((bs i).get j)).val) := by
  unfold rowPolynomial incidenceCount
  simp only [Nat.cast_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => colorHit_sum _

/-- The cyclic reduction of the row polynomial is the shifted placement sum. -/
theorem rowPolynomial_cyclic (s : Finset ι) (bs : ι → List (Color n)) :
    AdjoinRoot.mk (X ^ colorModulus n - 1) (rowPolynomial s bs) =
      AdjoinRoot.mk (X ^ colorModulus n - 1)
        ((1 + X ^ colorBlock n) * placementPolynomial s bs) := by
  let f := AdjoinRoot.mk (X ^ colorModulus n - 1 : (ZMod 2)[X])
  have hx : f X ^ colorModulus n = 1 := by
    rw [← map_pow, ← map_one f, ← sub_eq_zero, ← map_sub]
    exact AdjoinRoot.mk_self
  rw [rowPolynomial_eq_hits]
  unfold placementPolynomial
  simp only [Finset.mul_sum, map_sum, map_add, map_one, map_mul, map_pow]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let b := (bs i).get j
  change f X ^ b.val + f X ^ ((b.val + colorBlock n) % colorModulus n) =
    (1 + f X ^ colorBlock n) * f X ^ b.val
  rw [pow_mod_color _ hx, pow_add, add_mul, one_mul, mul_comm]

/-- Degree bound in the polynomial ring, even when the row is zero. -/
theorem rowPolynomial_natDegree_lt (s : Finset ι) (bs : ι → List (Color n)) :
    (rowPolynomial s bs).natDegree < colorModulus n := by
  have hm := (colorBlock_pos n).trans (colorBlock_lt n)
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt hm (by decide : 0 < 1))
  apply natDegree_sum_le_of_forall_le
  intro c _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  exact Nat.le_sub_one_of_lt c.isLt

/-- The row parity identity, for any finite selection of columns and all placement
lists, including the empty list. Both sides use the same actual quotient map. -/
theorem rowParity_iff (s : Finset ι) (bs : ι → List (Color n)) (e : ZMod 2) :
    rowPolynomial s bs = C e * (1 + X ^ colorBlock n) ↔
      colorValue s bs = AdjoinRoot.of (colorPolynomial n) e := by
  have hdeg : (C e * (1 + X ^ colorBlock n)).natDegree < colorModulus n := by
    apply (natDegree_C_mul_le _ _).trans_lt
    apply (natDegree_add_le _ _).trans_lt
    rw [natDegree_one, natDegree_X_pow, max_eq_right (Nat.zero_le _)]
    exact colorBlock_lt n
  have hev : colorValue s bs = AdjoinRoot.mk (colorPolynomial n) (placementPolynomial s bs) := by
    simp only [placementPolynomial, colorValue, tau, map_sum, map_pow, AdjoinRoot.mk_X]
  rw [cyclic_eq_iff _ _ (rowPolynomial_natDegree_lt s bs) hdeg,
    rowPolynomial_cyclic, AdjoinRoot.mk_eq_mk, hev, ← AdjoinRoot.mk_C, AdjoinRoot.mk_eq_mk,
    mul_comm (C e), ← mul_sub, ← color_factorization, mul_dvd_mul_iff_left (color_factor_ne_zero n)]

end LeanSF.QtKostka
