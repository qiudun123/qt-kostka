module

public import Papers.QtKostka.PartitionSorting
public import Papers.QtKostka.BlockBasis

/-!
# The singleton content in the incidence table

Type L has the standard fillings as its words. It also has the ordinary
monomials as its block monomials, with no internal invariance conditions.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ}

/-- The content (1ⁿ), also for n zero. -/
def onesContent (n : ℕ) : Fin n → ℕ := fun _ => 1

/-- This content has total size n. -/
theorem onesContent_total (n : ℕ) : IsWeakComposition n (onesContent n) := by
  simp [IsWeakComposition, onesContent]

/-- Each of its blocks contains precisely its own letter. -/
theorem mem_onesBlock (i j : Fin n) : i ∈ labelBlock n (onesContent n) j ↔ i = j := by
  simp only [mem_labelBlock, blockStart, blockEnd, onesContent, Finset.sum_const,
    smul_eq_mul, mul_one, Fin.card_Iio, Fin.card_Iic]
  omega

/-- No indices are internal to this composition. -/
theorem not_internal_ones (i : Fin (n-1)) : ¬ Internal (onesContent n) i := by
  rintro ⟨a, ha, hb⟩
  exact (smallLetter_lt i).ne (((mem_onesBlock _ _).mp ha).trans ((mem_onesBlock _ _).mp hb).symm)

/-- A standard word gives a filling of content (1ⁿ) with only itself as a refinement. -/
theorem refines_ones_iff (w : Fin n → Fin n) (T : StandardWord n) :
    IsRefinement (onesContent n) w T ↔ ⇑T = w := by
  simp only [refinement_iff_mem, mem_onesBlock, funext_iff]

/-- All standard words have singleton content. -/
theorem hasContent_ones (T : StandardWord n) : HasContent (onesContent n) T :=
  ((refines_ones_iff _ _).mpr rfl).content (onesContent_total n)

/-- Standard words identify with the L words without losing any fillings. -/
noncomputable def standardOnesEquiv (n : ℕ) : StandardWord n ≃ ContentWords n (onesContent n) where
  toFun T := ⟨T, hasContent_ones T⟩
  invFun w := standardize w.val
  left_inv T := Equiv.ext fun i =>
    congrFun ((refines_ones_iff _ _).mp (standardize_refines (hasContent_ones T))) i
  right_inv w := Subtype.ext ((refines_ones_iff _ _).mp (standardize_refines w.property))

/-- The full staircase of exponents satisfies the singleton conditions. -/
theorem artin_admissible_ones (e : ArtinExponent n) :
    IsAdmissible (onesContent n) (artinPowers e) := by
  intro a
  constructor
  · intro i hi j hj _
    rw [(mem_onesBlock i a).mp hi, (mem_onesBlock j a).mp hj]
  · intro i hi
    rw [(mem_onesBlock i a).mp hi]
    have h := (e a).isLt
    simp only [blockEnd, onesContent, Finset.sum_const, smul_eq_mul,
      Fin.card_Iic, mul_one, artinPowers]
    omega

/-- The sole rearrangement of an L index is the original exponent. -/
theorem rearrangements_ones (e : Admissible n (onesContent n)) :
    rearrangements e = {e.val} := by
  ext u
  rw [mem_rearrangements, Finset.mem_singleton]
  constructor
  · rintro ⟨σ, hs, he⟩
    apply artinPowers_injective
    funext i
    have hi := (mem_onesBlock _ _).mp ((hs i i).mp ((mem_onesBlock _ _).mpr rfl))
    rw [he, hi]
  · rintro rfl
    exact rearranges_refl _ _

/-- The actual block monomial reduces to the ordinary monomial in (83). -/
theorem blockMonomial_ones (R : Type*) [CommRing R] (e : Admissible n (onesContent n)) :
    blockMonomial R e = ∏ i, MvPolynomial.X i ^ (e.val i).val := by
  rw [blockMonomial, rearrangements_ones, Finset.sum_singleton]

/-- Singleton invariants impose no conditions on a polynomial function. -/
theorem blockInvariants_ones (μ : Nat.Partition n) (rev : Bool) (d : ℤ) :
    blockInvariants (onesContent n) (tau n) (fillingOperator μ rev) (fillingSpace μ d) =
      fillingSpace μ d := by
  ext f
  rw [mem_blockInvariants]
  exact and_iff_left (fun i h => (not_internal_ones i h).elim)

end LeanSF.QtKostka
