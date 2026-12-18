module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.NormNum

/-!
# The color field

For a nonempty diagram we choose the least power of three strictly above
twice its size. The field arguments work for every positive power of three.
We use a cyclotomic factor degree theorem over the prime field, reducing the
irreducibility question to the order of two modulo that power.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Polynomial

/-- The number `h` of triples of colors. For the empty diagram we use
the same extension with three colors, without asserting minimality. -/
def colorBlock (n : ℕ) : ℕ := 3 ^ Nat.log 3 (2 * n)

/-- The color modulus `M = 3h`. -/
def colorModulus (n : ℕ) : ℕ := 3 ^ (Nat.log 3 (2 * n) + 1)

/-- The color set splits into three equal intervals. -/
theorem colorModulus_eq (n : ℕ) : colorModulus n = 3 * colorBlock n := by
  rw [colorModulus, pow_succ', colorBlock]

/-- The modulus separates all labels up to twice the size. -/
theorem twice_lt_colorModulus (n : ℕ) : 2 * n < colorModulus n :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 3) _

/-- Minimality among all powers of three for the range of the paper. -/
theorem colorModulus_min {n : ℕ} (hn : 0 < n) {a : ℕ} (ha : 2 * n < 3 ^ a) :
    colorModulus n ≤ 3 ^ a := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mpr
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
    (lt_of_le_of_lt (Nat.pow_log_le_self 3 (by omega : 2 * n ≠ 0)) ha)

/-- The order of four modulo the next power of three. -/
theorem orderOf_four_mod_three_pow (k : ℕ) :
    orderOf (4 : ZMod (3 ^ (k + 1))) = 3 ^ k := by
  convert ZMod.orderOf_one_add_prime Nat.prime_three (by decide) k using 2
  norm_num

/-- Reduction modulo three forces the order of two to be even.
Squaring then gives the full order by the order of four. -/
theorem orderOf_two_mod_three_pow (k : ℕ) :
    orderOf (2 : ZMod (3 ^ (k + 1))) = 2 * 3 ^ k := by
  have he : 2 ∣ orderOf (2 : ZMod (3 ^ (k + 1))) := by
    let f := ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero k)) (ZMod 3)
    have h := orderOf_map_dvd f.toMonoidHom (2 : ZMod (3 ^ (k + 1)))
    have h2 : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
    change orderOf (f 2) ∣ _ at h
    rwa [map_ofNat, h2] at h
  have h := orderOf_pow_of_dvd (by decide : 2 ≠ 0) he
  rw [show (2 : ZMod (3 ^ (k + 1))) ^ 2 = 4 by norm_num,
    orderOf_four_mod_three_pow] at h
  exact (Nat.mul_div_cancel' he).symm.trans (congrArg (2 * ·) h.symm)

/-- The actual trinomial of the incidence construction. -/
noncomputable def colorPolynomial (n : ℕ) : (ZMod 2)[X] :=
  1 + X ^ colorBlock n + X ^ (2 * colorBlock n)

/-- The trinomial is the cyclotomic polynomial for the color modulus. -/
theorem colorPolynomial_eq_cyclotomic (n : ℕ) :
    colorPolynomial n = cyclotomic (colorModulus n) (ZMod 2) := by
  rw [colorModulus, cyclotomic_prime_pow_eq_geom_sum Nat.prime_three]
  rw [colorPolynomial, mul_comm 2 (colorBlock n), pow_mul]
  simp only [colorBlock, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, pow_zero, pow_one]

/-- Degree of the polynomial defining the extension. -/
theorem colorPolynomial_natDegree (n : ℕ) :
    (colorPolynomial n).natDegree = 2 * colorBlock n := by
  rw [colorPolynomial_eq_cyclotomic, natDegree_cyclotomic, colorModulus,
    Nat.totient_prime_pow_succ Nat.prime_three, mul_comm 2 (colorBlock n)]
  rfl

/-- The full multiplicative order forces irreducibility over the field of two elements. -/
theorem colorPolynomial_irreducible (n : ℕ) : Irreducible (colorPolynomial n) := by
  have hodd : ¬2 ∣ colorModulus n := fun h =>
    (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h)
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree hodd
  · exact dvd_of_eq (colorPolynomial_eq_cyclotomic n)
  · rw [colorPolynomial_natDegree, ← orderOf_injective _ Units.coeHom_injective,
      Units.coeHom_apply, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
    exact (orderOf_two_mod_three_pow _).symm

/-- The quotient of the polynomial ring over the binary field by the trinomial. -/
abbrev ColorField (n : ℕ) := AdjoinRoot (colorPolynomial n)

/-- The residue class of the polynomial variable. -/
noncomputable def tau (n : ℕ) : ColorField n := AdjoinRoot.root (colorPolynomial n)

/-- The quotient is a field. -/
theorem colorField_isField (n : ℕ) : IsField (ColorField n) :=
  AdjoinRoot.isField_iff_irreducible.mpr (colorPolynomial_irreducible n)

/-- The image of the variable is a primitive root of the specified order. -/
theorem tau_isPrimitiveRoot (n : ℕ) : IsPrimitiveRoot (tau n) (colorModulus n) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have h2 : (colorModulus n : ZMod 2) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h)
  let _ : NeZero (colorModulus n : ColorField n) := by
    constructor
    simpa using (map_ne_zero_iff (AdjoinRoot.of (colorPolynomial n))
      (AdjoinRoot.of (colorPolynomial n)).injective).mpr h2
  apply isRoot_cyclotomic_iff.mp
  have h := AdjoinRoot.isRoot_root (colorPolynomial n)
  change IsRoot (cyclotomic (colorModulus n) (AdjoinRoot (colorPolynomial n)))
    (AdjoinRoot.root (colorPolynomial n))
  rw [← map_cyclotomic _ (AdjoinRoot.of (colorPolynomial n))]
  exact (congrArg (fun p : (ZMod 2)[X] => IsRoot (p.map (AdjoinRoot.of (colorPolynomial n)))
    (AdjoinRoot.root (colorPolynomial n))) (colorPolynomial_eq_cyclotomic n)).mp h

/-- Both assertions of the field lemma, for the actual quotient and its generator. -/
theorem colorField_and_order (n : ℕ) :
    IsField (ColorField n) ∧ orderOf (tau n) = colorModulus n :=
  ⟨colorField_isField n, (tau_isPrimitiveRoot n).eq_orderOf.symm⟩

end LeanSF.QtKostka
