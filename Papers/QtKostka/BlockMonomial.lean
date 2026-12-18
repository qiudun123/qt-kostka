module

public import Papers.QtKostka.Rearrangements

/-!
# The block monomial of an admissible exponent

The support consists of distinct rearrangements. Variable permutations
within a block permute this finite set, so the polynomial is symmetric
before specialization. We also control each individual variable degree.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial

variable {n k : ℕ} {α : Fin k → ℕ} {σ : StandardWord n}

/-- Reindex an exponent by a block permutation, retaining the exact digits. -/
def permuteDigits (hα : IsWeakComposition n α) (e : Admissible n α) (hσ : BlockPerm α σ)
    (u : ArtinExponent n) (hu : u ∈ rearrangements e) : ArtinExponent n :=
  fun i => ⟨(u (σ i)).val,
    ((mem_rearrangements.mp hu).trans (f := artinPowers u) (g := artinPowers u ∘ σ)
      ⟨σ, hσ, fun _ => rfl⟩).artin_bound e.property hα i⟩

/-- Permuting the digits stays within the same set of distinct vectors. -/
theorem permuteDigits_mem (hα : IsWeakComposition n α) (e : Admissible n α) (hσ : BlockPerm α σ)
    (u : ArtinExponent n) (hu : u ∈ rearrangements e) :
    permuteDigits hα e hσ u hu ∈ rearrangements e :=
  mem_rearrangements.mpr ((mem_rearrangements.mp hu).trans ⟨σ, hσ, fun _ => rfl⟩)

/-- Undoing the permutation recovers all digits. -/
theorem permuteDigits_inverse (hα : IsWeakComposition n α) (e : Admissible n α)
    (hσ : BlockPerm α σ) (u : ArtinExponent n) (hu : u ∈ rearrangements e) :
    permuteDigits hα e hσ.symm (permuteDigits hα e hσ u hu)
      (permuteDigits_mem hα e hσ u hu) = u := by
  apply artinPowers_injective
  funext i
  change artinPowers u (σ (σ.symm i)) = artinPowers u i
  rw [Equiv.apply_symm_apply]

/-- Formula (47) over an arbitrary commutative ring of coefficients. -/
noncomputable def blockMonomial (R : Type*) [CommRing R] (e : Admissible n α) :
    MvPolynomial (Fin n) R :=
  ∑ u ∈ rearrangements e, ∏ i, X i ^ (u i).val

variable {R : Type*} [CommRing R]

/-- Symmetry in the variables of each block as a polynomial identity. -/
theorem blockMonomial_rename (hα : IsWeakComposition n α) (e : Admissible n α)
    (hσ : BlockPerm α σ) : rename σ (blockMonomial R e) = blockMonomial R e := by
  rw [blockMonomial, map_sum]
  refine Finset.sum_bij' (permuteDigits hα e hσ.symm) (permuteDigits hα e hσ)
    (permuteDigits_mem hα e hσ.symm) (permuteDigits_mem hα e hσ)
    (permuteDigits_inverse hα e hσ.symm) (permuteDigits_inverse hα e hσ) ?_
  intro u hu
  rw [map_prod]
  apply Fintype.prod_equiv σ
  intro i
  rw [map_pow, rename_X]
  change (X (σ i) : MvPolynomial (Fin n) R) ^ (u i).val =
    X (σ i) ^ artinPowers u (σ.symm (σ i))
  rw [Equiv.symm_apply_apply]
  rfl

/-- The total degree is at most the weight of the sorted exponent. -/
theorem blockMonomial_totalDegree [Nontrivial R] (e : Admissible n α) :
    (blockMonomial R e).totalDegree ≤ admissibleWeight e := by
  apply totalDegree_finsetSum_le
  intro u hu
  refine (totalDegree_finsetProd _ _).trans ?_
  simp only [totalDegree_X_pow]
  exact (mem_rearrangements.mp hu).weight.le

/-- Each variable in block a has degree at most n minus the end of a. -/
theorem blockMonomial_degreeOf [Nontrivial R] (e : Admissible n α)
    {a : Fin k} {i : Fin n} (hi : i ∈ labelBlock n α a) :
    (blockMonomial R e).degreeOf i ≤ n - blockEnd α a := by
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun u hu => ?_)
  refine (degreeOf_prod_le i _ _).trans ?_
  rw [Finset.sum_eq_single i]
  · refine (degreeOf_pow_le i _ _).trans ?_
    rw [degreeOf_X, ite_eq_left rfl, mul_one]
    exact (mem_rearrangements.mp hu).bound e.property hi
  · exact fun j _ hj => degreeOf_X_pow_of_ne _ hj.symm
  · simp

/-- In particular each exponent is strictly inside the Artin staircase. -/
theorem blockMonomial_degreeOf_lt [Nontrivial R] (e : Admissible n α)
    (hα : IsWeakComposition n α) (i : Fin n) :
    (blockMonomial R e).degreeOf i < n - i.val := by
  obtain ⟨a, hi⟩ := exists_block_letter hα i
  apply (blockMonomial_degreeOf e hi).trans_lt
  have hl := (mem_labelBlock.mp hi).2
  omega

end LeanSF.QtKostka
