module

public import Papers.QtKostka.BlockBasis
public import Papers.QtKostka.BlockCount
public import Papers.QtKostka.BlockSeries

/-!
# The degree distribution before division

Successive differences of the two equal cumulative counts compare every
coefficient. Splitting the exponents into blocks then gives the numerator
after multiplication by all of the factors in the denominator.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ} {R : Type*} [CommRing R]

/-- Split an integer cutoff into its last degree and the preceding levels. -/
theorem cardinal_step {A : Type*} [Fintype A] (f : A → ℕ) (d : ℕ) :
    (Finset.univ.filter (fun i => f i = d)).card +
      (Finset.univ.filter (fun i => (f i : ℤ) ≤ (d : ℤ) - 1)).card =
      (Finset.univ.filter (fun i => (f i : ℤ) ≤ (d : ℤ))).card := by
  let s := Finset.univ.filter (fun i => (f i : ℤ) ≤ (d : ℤ))
  have h₁ : s.filter (fun i => f i = d) = Finset.univ.filter (fun i => f i = d) := by
    ext i
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have h₂ : s.filter (fun i => ¬ f i = d) =
      Finset.univ.filter (fun i => (f i : ℤ) ≤ (d : ℤ) - 1) := by
    ext i
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [← h₁, ← h₂, Finset.card_filter_add_card_filter_not]

/-- Equal counts of the individual degrees of words and admissible exponents. -/
theorem degree_card_eq (μ : Nat.Partition n) (hα : IsWeakComposition n α) (d : ℕ) :
    (Finset.univ.filter (fun w : ContentWords n α => fillingDegree μ w.val = d)).card =
      (Finset.univ.filter (fun e : Admissible n α => admissibleWeight e = d)).card := by
  have hw := cardinal_step (fun w : ContentWords n α => fillingDegree μ w.val) d
  have he := cardinal_step (fun e : Admissible n α => admissibleWeight e) d
  change _ + (lowContent μ ((d : ℤ) - 1) α).card = (lowContent μ d α).card at hw
  rw [← card_lowAdmissible μ hα, ← card_lowAdmissible μ hα] at hw
  exact Nat.add_right_cancel (hw.trans he.symm)

/-- Express a finite power sum in terms of its coefficient counts. -/
theorem sum_powers_by_level {A : Type*} [Fintype A] (z : R) (f : A → ℕ)
    (N : ℕ) (hf : ∀ i, f i ≤ N) :
    (∑ i, z ^ f i) =
      ∑ d ∈ Finset.range (N+1), (Finset.univ.filter (fun i => f i = d)).card • z ^ d := by
  have h : ∀ i ∈ Finset.univ, f i ∈ Finset.range (N+1) :=
    fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hf i))
  rw [← Finset.sum_fiberwise_of_maps_to' h (fun j => z ^ j)]
  simp only [Finset.sum_const]

/-- The word generating function in (54). -/
noncomputable def degreeSeries (μ : Nat.Partition n) (α : Fin k → ℕ) (z : R) : R :=
  ∑ w : ContentWords n α, z ^ fillingDegree μ w.val

/-- The middle sum of (54). -/
noncomputable def admissibleSeries (n : ℕ) (α : Fin k → ℕ) (z : R) : R :=
  ∑ e : Admissible n α, z ^ admissibleWeight e

/-- First equality in (54), without any restriction on the value of z. -/
theorem degreeSeries_eq (μ : Nat.Partition n) (hα : IsWeakComposition n α) (z : R) :
    degreeSeries μ α z = admissibleSeries n α z := by
  rw [degreeSeries, admissibleSeries,
    sum_powers_by_level z (fun w : ContentWords n α => fillingDegree μ w.val)
      (n.choose 2) (fun w => fillingDegree_le μ w.val),
    sum_powers_by_level z admissibleWeight (n.choose 2) (admissibleWeight_le hα)]
  simp only [degree_card_eq μ hα]

/-- The sum factors into independent choices of each weakly increasing block. -/
theorem admissibleSeries_prod (hα : IsWeakComposition n α) (z : R) :
    admissibleSeries n α z = ∏ a, blockSeries z (α a) (n - blockEnd α a) := by
  simp only [admissibleSeries, blockSeries]
  rw [Fintype.prod_sum (fun a (v : BlockSequence (α a) (n - blockEnd α a)) => z ^ blockWeight v)]
  refine Fintype.sum_equiv (digitBlocksEquiv hα) _ _ fun e => ?_
  rw [admissibleWeight_eq_sum hα, Finset.prod_pow_eq_pow_sum]

/-- Multiplication by the original denominator yields the full numerator. -/
theorem admissibleSeries_mul (hα : IsWeakComposition n α) (z : R) :
    admissibleSeries n α z * ∏ a, qProduct z (α a) = qProduct z n := by
  rw [admissibleSeries_prod hα, ← Finset.prod_mul_distrib]
  apply prod_over_blocks hα _ _ (qProduct_zero z)
  intro a
  rw [blockSeries_mul, block_length_add_bound hα]

end LeanSF.QtKostka
