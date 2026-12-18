module

public import Papers.QtKostka.DegreeSeries

/-!
# The generating function for the degree of a word

The indeterminate lives in the fraction field of the univariate
polynomial ring. Every displayed denominator is proved nonzero there.
The equality of coefficient counts also states shape independence
directly in the natural numbers.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ}

/-- The independent variable z occurring in (54) and (55). -/
noncomputable def degreeVariable : FractionRing (Polynomial ℚ) :=
  algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) Polynomial.X

/-- No positive power of the indeterminate is one. -/
theorem degreeVariable_pow_ne_one (j : ℕ) : degreeVariable ^ (j+1) ≠ 1 := by
  intro h
  have he : (Polynomial.X : Polynomial ℚ) ^ (j+1) = 1 := by
    apply IsFractionRing.injective (Polynomial ℚ) (FractionRing (Polynomial ℚ))
    rw [map_pow, map_one]
    exact h
  have hd := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hd
  omega

/-- Nonvanishing includes the degree-zero factor. -/
theorem qProduct_ne_zero (m : ℕ) : qProduct degreeVariable m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (degreeVariable_pow_ne_one j).symm

/-- Equation (55) as an equality of rational functions, without hypotheses. -/
theorem oneBlockSum (a b : ℕ) :
    (∑ v : BlockSequence a b, degreeVariable ^ blockWeight v) =
      qProduct degreeVariable (a+b) /
        (qProduct degreeVariable a * qProduct degreeVariable b) :=
  blockSeries_div _ _ _ (mul_ne_zero (qProduct_ne_zero _) (qProduct_ne_zero _))

/-- The intermediate product of the individual rational expressions. -/
theorem admissibleSeries_product_div (hα : IsWeakComposition n α) :
    admissibleSeries n α degreeVariable =
      ∏ a, qProduct degreeVariable (n - blockStart α a) /
        (qProduct degreeVariable (α a) * qProduct degreeVariable (n - blockEnd α a)) := by
  rw [admissibleSeries_prod hα]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← block_length_add_bound hα a]
  exact oneBlockSum _ _

/-- The second equality of (54), with precisely the product over all letters. -/
theorem admissibleSeries_div (hα : IsWeakComposition n α) :
    admissibleSeries n α degreeVariable =
      qProduct degreeVariable n / ∏ a, qProduct degreeVariable (α a) := by
  have h : (∏ a, qProduct degreeVariable (α a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => qProduct_ne_zero _
  rw [eq_div_iff h, admissibleSeries_mul hα]

/-- Corollary 4.9 as a rational function identity and equality of the exact histograms. -/
def DegreeDistribution : Prop :=
  ∀ (n k : ℕ) (μ : Nat.Partition n) (α : Fin k → ℕ), IsWeakComposition n α →
    (∑ w : ContentWords n α, degreeVariable ^ fillingDegree μ w.val) =
      (∑ e : Admissible n α, degreeVariable ^ admissibleWeight e) ∧
    (∑ e : Admissible n α, degreeVariable ^ admissibleWeight e) =
      qProduct degreeVariable n / (∏ a, qProduct degreeVariable (α a)) ∧
    ∀ (ν : Nat.Partition n) (d : ℕ),
      (Finset.univ.filter (fun w : ContentWords n α => fillingDegree μ w.val = d)).card =
      (Finset.univ.filter (fun w : ContentWords n α => fillingDegree ν w.val = d)).card

/-- The exact formula and the independence of the diagram, in all degrees. -/
theorem degreeDistribution : DegreeDistribution := by
  intro n k μ α hα
  exact ⟨degreeSeries_eq μ hα _, admissibleSeries_div hα, fun ν d =>
    (degree_card_eq μ hα d).trans (degree_card_eq ν hα d).symm⟩

end LeanSF.QtKostka
