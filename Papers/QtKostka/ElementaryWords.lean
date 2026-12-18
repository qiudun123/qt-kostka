module

public import Papers.QtKostka.StrictImagesEquiv
public import Papers.QtKostka.AllTableaux

/-!
# The finite elementary product

Expand each elementary polynomial by subsets. Block sorting is a
bijection, and disjointness of the blocks gives the equality of
monomials, including for an empty part or alphabet.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}

/-- The selected entries in all image sets give exactly the product over the word. -/
theorem prod_strictImages (hβ : IsWeakComposition n β) {M : Type*} [CommMonoid M]
    (w : {v : Fin n → Fin k // BlockStrict β v}) (X : Fin k → M) :
    (∏ a, ∏ i ∈ (strictImages hβ w a).val, X i) = ∏ j, X (w.val j) := by
  have hd : (↑(Finset.univ : Finset (Fin l)) : Set (Fin l)).PairwiseDisjoint (labelBlock n β) :=
    fun _ _ _ _ h => Finset.disjoint_left.mpr fun _ hi hj => h (labelBlock_unique hi hj)
  calc
    _ = ∏ a, ∏ i ∈ labelBlock n β a, X (w.val i) := by
      exact Finset.prod_congr rfl fun a _ => Finset.prod_image (w.property a).injOn
    _ = _ := by rw [← Finset.prod_biUnion hd, labelBlocks_cover hβ]

/-- Product of the elementary symmetric polynomials realized by strict blocks. -/
theorem prod_esymm_strict (R : Type*) [CommRing R] (hβ : IsWeakComposition n β) (k : ℕ) :
    (∏ a, MvPolynomial.esymm (Fin k) R (β a)) =
      ∑ w : {v : Fin n → Fin k // BlockStrict β v}, ∏ i, MvPolynomial.X (w.val i) := by
  let W := fun (a : Fin l) (s : ↥(Finset.univ.powersetCard (β a) : Finset (Finset (Fin k)))) =>
    ∏ i ∈ s.val, (MvPolynomial.X i : MvPolynomial (Fin k) R)
  have he (a : Fin l) : MvPolynomial.esymm (Fin k) R (β a) = ∑ s, W a s :=
    (Finset.sum_coe_sort _ (fun s => ∏ i ∈ s, MvPolynomial.X i)).symm
  simp_rw [he]
  rw [Fintype.prod_sum W]
  symm
  apply Fintype.sum_equiv (strictImagesEquiv hβ k)
  intro w
  exact (prod_strictImages hβ w MvPolynomial.X).symm

end LeanSF.QtKostka
