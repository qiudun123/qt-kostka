module

public import Papers.QtKostka.SortedBlocks

/-!
# The difference basis in the proof of Lemma 5.1

Replace each unsorted basis vector by its difference with the sorted
vector, fixing all sorted vectors. Adding back the same sorted vector
gives the exact inverse, over any commutative coefficient ring.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A triangular change of coordinates with a scalar multiple of the sorted vector. -/
noncomputable def sortedChange (β : Fin l → ℕ) (B : Module.Basis (ContentWords n α) R V)
    (c : R) : Module.End R V :=
  B.constr R fun w => if w = blockSort β w then B w else B w + c • B (blockSort β w)

/-- Formula for the change of basis. -/
theorem sortedChange_apply (β : Fin l → ℕ) (B : Module.Basis (ContentWords n α) R V)
    (c : R) (w : ContentWords n α) :
    sortedChange β B c (B w) =
      if w = blockSort β w then B w else B w + c • B (blockSort β w) := by
  rw [sortedChange, Module.Basis.constr_basis]

/-- Sorted basis vectors are fixed. -/
theorem sortedChange_sorted (hβ : IsWeakComposition n β) (B : Module.Basis (ContentWords n α) R V)
    (c : R) (w : ContentWords n α) :
    sortedChange β B c (B (blockSort β w)) = B (blockSort β w) := by
  rw [sortedChange_apply, ite_eq_left (blockSort_twice hβ w).symm]

/-- Opposite changes cancel on the entire space. -/
theorem sortedChange_comp (hβ : IsWeakComposition n β)
    (B : Module.Basis (ContentWords n α) R V) {a b : R} (hab : b+a = 0) :
    (sortedChange β B b).comp (sortedChange β B a) = LinearMap.id := by
  apply B.ext
  intro w
  rw [LinearMap.comp_apply, LinearMap.id_apply, sortedChange_apply]
  split_ifs with he
  · rw [sortedChange_apply, ite_eq_left he]
  · rw [map_add, map_smul, sortedChange_sorted hβ, sortedChange_apply, ite_eq_right he,
      add_assoc, ← add_smul, hab, zero_smul, add_zero]

/-- The family in Lemma 5.1 indexed by the same words as the original basis. -/
noncomputable def differenceBasis (hβ : IsWeakComposition n β)
    (B : Module.Basis (ContentWords n α) R V) : Module.Basis (ContentWords n α) R V :=
  B.map (LinearEquiv.ofLinearMap (sortedChange β B (-1)) (sortedChange β B 1)
    (sortedChange_comp hβ B (neg_add_cancel 1)) (sortedChange_comp hβ B (add_neg_cancel 1)))

/-- The two disjoint families of the displayed basis have the stated entries. -/
theorem differenceBasis_apply (hβ : IsWeakComposition n β)
    (B : Module.Basis (ContentWords n α) R V) (w : ContentWords n α) :
    differenceBasis hβ B w = if w = blockSort β w then B w else B w - B (blockSort β w) := by
  rw [differenceBasis, Module.Basis.map_apply]
  change sortedChange β B (-1) (B w) = _
  rw [sortedChange_apply, neg_one_smul, sub_eq_add_neg]

end LeanSF.QtKostka
