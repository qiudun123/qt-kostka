module

public import Papers.QtKostka.InvariantFunctions
public import Papers.QtKostka.OrbitBasis

/-!
# The numerical criteria in the Hecke section

Record the strict bound on the labels, the size of the staircase,
and the product identity with its denominator in the color field.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- The common upper bound on all the French labels is below the period. -/
theorem box_range_lt (μ : Nat.Partition n) : n + width μ - 1 < colorModulus n := by
  have := width_le μ
  have := twice_lt_colorModulus n
  omega

/-- The product of the staircase lengths counts the full set of standard fillings. -/
theorem staircase_product (n : ℕ) :
    (∏ i : Fin n, (n - i.val)) = Fintype.card (StandardWord n) := by
  have h := card_artinExponent n
  simp only [ArtinExponent, Fintype.card_pi, Fintype.card_fin] at h
  unfold StandardWord
  rwa [Fintype.card_perm, Fintype.card_fin]

/-- The generator parameter differs from one even in the empty case. -/
theorem tau_ne_one (n : ℕ) : tau n ≠ 1 := by
  have h : 1 < colorModulus n := lt_of_le_of_lt (colorBlock_pos n) (colorBlock_lt n)
  simpa only [pow_one] using (tau_isPrimitiveRoot n).pow_ne_one_of_pos_of_lt
    (by decide : 1 ≠ 0) h

/-- The left and right eigenvalues in the fixed vector test are distinct. -/
theorem tau_ne_neg_one (n : ℕ) : tau n ≠ -1 := by
  let _ : CharP (ColorField n) 2 := colorField_charP n
  rw [CharTwo.neg_eq]
  exact tau_ne_one n

/-- Nonzero denominator in the displayed semisimplicity criterion. -/
theorem hecke_denominator_ne_zero (n : ℕ) : (1 - tau n) ^ n ≠ 0 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact pow_ne_zero _ (sub_ne_zero.mpr (tau_ne_one n).symm)

/-- The actual ratio in the field and its nonvanishing. -/
theorem hecke_product_ratio (n : ℕ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    (∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), tau n ^ j) =
      (∏ i ∈ Finset.range n, (1 - tau n ^ (i + 1))) / (1 - tau n) ^ n ∧
    (∏ i ∈ Finset.range n, (1 - tau n ^ (i + 1))) / (1 - tau n) ^ n ≠ 0 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact ⟨(eq_div_iff (hecke_denominator_ne_zero n)).mpr (hecke_product_mul n),
    div_ne_zero (hecke_numerator_ne_zero n) (hecke_denominator_ne_zero n)⟩


end LeanSF.QtKostka
