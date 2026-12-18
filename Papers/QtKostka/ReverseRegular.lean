module

public import Papers.QtKostka.SpechtTableau

/-!
# Reversal on the regular basis

Reversal of a reduced simple expression is reduced at the inverse
permutation. Consequently the generator-fixing anti-involution fixes
the unnormalized row element exactly.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ} {R : Type*} [CommRing R]

open MulOpposite

/-- Generator-fixing anti-involution, as a linear map on the algebra. -/
noncomputable def reverseHecke (n : ℕ) (t : R) : Module.End R (Hecke n t) where
  toFun p := unop (reversal n t p)
  map_add' p q := by rw [map_add, unop_add]
  map_smul' c p := by rw [map_smul, unop_smul, RingHom.id_apply]

/-- Products are reversed. -/
theorem reverseHecke_mul {t : R} (p q : Hecke n t) :
    reverseHecke n t (p*q) = reverseHecke n t q * reverseHecke n t p := by
  change unop (reversal n t (p*q)) = _
  rw [map_mul, unop_mul]
  rfl

/-- The second reversal recovers the original element. -/
theorem reverseHecke_twice {t : R} (p : Hecke n t) :
    reverseHecke n t (reverseHecke n t p) = p := reversal_involutive n t p

/-- Generator products are read backwards. -/
theorem reverseHecke_rowProduct (t : R) (r : List (Fin (n-1))) :
    reverseHecke n t (rowProduct n t r) = rowProduct n t r.reverse := by
  induction r with
  | nil =>
    change unop (reversal n t 1) = 1
    rw [map_one, unop_one]
  | cons i r ih =>
    have hg : reverseHecke n t (generator n t i) = generator n t i :=
      congrArg unop (reversal_generator n t i)
    rw [rowProduct_cons, reverseHecke_mul, hg, ih, List.reverse_cons, rowProduct, rowProduct,
      List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]

/-- Computing a regular basis vector by an arbitrary expression of the right length. -/
theorem regularBasis_eq_product (t : R) (σ : StandardWord n) (r : List (Fin (n-1)))
    (he : swapPermutation n r = σ) (hl : ordinaryInversions σ = r.length) :
    regularBasis n t σ = rowProduct n t r := by
  obtain ⟨w,hw⟩ := (singletonRows n).surjective σ
  have hs : rowPermutation w.val = σ := hw
  have hlen : ordinaryInversions w.val = r.length :=
    (rowPermutation_inversions w.val).symm.trans ((congrArg
      (fun π : StandardWord n => ordinaryInversions π) hs).trans hl)
  have hr : RowReduced w.val r := rowReduced_iff.mpr ⟨he.trans hs.symm,hlen⟩
  exact (congrArg (regularBasis n t) hs.symm).trans
    (@RowReduced.product n n R _ w.val r hr t).symm

/-- Every permutation admits a representative of exactly its inversion length. -/
theorem regular_reduced_exists (σ : StandardWord n) :
    ∃ r : List (Fin (n-1)), swapPermutation n r = σ ∧ ordinaryInversions σ = r.length := by
  obtain ⟨w,hw⟩ := (singletonRows n).surjective σ
  have hs : rowPermutation w.val = σ := hw
  refine ⟨leftmostSteps w.val,(swapPermutation_leftmostSteps w.val).trans hs,?_⟩
  rw [← hs, rowPermutation_inversions, leftmostSteps_length]

/-- On the regular basis the anti-involution inverts the indexing permutation. -/
theorem reverseHecke_regularBasis (t : R) (σ : StandardWord n) :
    reverseHecke n t (regularBasis n t σ) = regularBasis n t σ.symm := by
  obtain ⟨r,he,hl⟩ := regular_reduced_exists σ
  rw [regularBasis_eq_product t σ r he hl, reverseHecke_rowProduct]
  symm
  apply regularBasis_eq_product
  · rw [swapPermutation_reverse, he]
  · rw [ordinaryInversions_symm, List.length_reverse, hl]

end LeanSF.QtKostka
