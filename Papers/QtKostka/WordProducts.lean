module

public import Papers.QtKostka.WordLength

/-!
# Reduced row products on the cyclic vector

The order of the factors is the order in the simple expression of
the row permutation. The rightmost factor acts first. No particular
choice of a reduced expression is made in the action formula.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke

variable {n k : ℕ} {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {t : R} {α : Fin k → ℕ} {w : ContentWords n α} {r : List (Fin (n-1))}

/-- The indicated product of simple generators in the presented algebra. -/
noncomputable def rowProduct (n : ℕ) (t : R) (r : List (Fin (n-1))) : Hecke n t :=
  (r.map (generator n t)).prod

/-- The first letter gives a factor on the left. -/
theorem rowProduct_cons (t : R) (i : Fin (n-1)) (r : List (Fin (n-1))) :
    rowProduct n t (i :: r) = generator n t i * rowProduct n t r := by
  rw [rowProduct, List.map_cons, List.prod_cons, rowProduct]

/-- Mapping this product to any representation gives the reverse chronological action. -/
theorem rowProduct_action (ρ : Hecke n t →ₐ[R] Module.End R V) (r : List (Fin (n-1))) :
    ρ (rowProduct n t r) = oppositeProduct (fun i => ρ (generator n t i)) r := by
  induction r with
  | nil => rw [rowProduct, List.map_nil, List.prod_nil, map_one, oppositeProduct]
  | cons i r ih => rw [rowProduct_cons, map_mul, ih, oppositeProduct]

/-- The action of a reduced product on the sorted vector is the indicated word vector. -/
theorem RowReduced.action (h : RowReduced w.val r) (t : R) :
    wordAction n α t (rowProduct n t r) (sortedVector R w.property.total) =
      wordBasis R n α w := by
  induction r generalizing w with
  | nil =>
    have hw := ordinaryInversions_eq_zero_iff.mp (rowReduced_iff.mp h).2
    rw [rowProduct, List.map_nil, List.prod_nil, map_one, Module.End.one_apply, sortedVector,
      ← eq_sortedContent w hw]
  | cons i r ih =>
    have ha : (wordStep i w).val (smallLetter i) < (wordStep i w).val (largeLetter i) := by
      rw [wordStep_small, wordStep_large]
      exact h.fall
    rw [rowProduct_cons, map_mul, Module.End.mul_apply, ih h.tail, wordAction_generator,
      wordGenerator_rise t ha, wordStep_twice]

/-- The usual choice of row vector obtained by sorting at the leftmost descent. -/
theorem rowProduct_leftmost (w : ContentWords n α) (t : R) :
    wordAction n α t (rowProduct n t (leftmostSteps w.val)) (sortedVector R w.property.total) =
      wordBasis R n α w :=
  (rowReduced_leftmost w.val).action t

/-- The tensor attached to a row reading is independent of the choice of reduced expression. -/
theorem RowReduced.tensor (h : RowReduced w.val r) (t : R) :
    inducedTensor α n t (rowProduct n t r) 1 =
      (inducedWords w.property.total t).symm (wordBasis R n α w) := by
  apply (inducedWords w.property.total t).eq_symm_apply.mpr
  rw [inducedWords_tensor, h.action]

end LeanSF.QtKostka
