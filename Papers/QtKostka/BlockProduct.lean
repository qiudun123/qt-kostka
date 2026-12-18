module

public import Papers.QtKostka.BlockSequence
public import Papers.QtKostka.Rearrangements
public import Mathlib.Data.Finset.Sort

/-!
# Factoring the admissible set into independent blocks

The increasing enumeration of each label interval supplies the local
index of a digit. Joining the blocks is well-defined because the label
intervals are disjoint and cover every position, even with empty parts.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ}

/-- The Cartesian product of all weakly increasing blocks. -/
abbrev DigitBlocks (n : ℕ) (α : Fin k → ℕ) :=
  (a : Fin k) → BlockSequence (α a) (n - blockEnd α a)

/-- Increasing enumeration of the standard labels of a letter. -/
noncomputable def blockLabels (hα : IsWeakComposition n α) (a : Fin k) :
    Fin (α a) ≃o ↥(labelBlock n α a) :=
  (labelBlock n α a).orderIsoOfFin (card_labelBlock hα a)

/-- Restrict an exponent to each of its label intervals. -/
noncomputable def splitDigits (hα : IsWeakComposition n α) (e : Admissible n α) :
    DigitBlocks n α := fun a =>
  ⟨fun j => ⟨artinPowers e.val (blockLabels hα a j).val,
    Nat.lt_succ_of_le ((e.property a).2 _ (blockLabels hα a j).property)⟩,
    fun i j hij => (e.property a).1 (blockLabels hα a i).property
      (blockLabels hα a j).property ((blockLabels hα a).monotone hij)⟩

/-- Read a digit in the uniquely determined block of its standard index. -/
noncomputable def joinDigits (hα : IsWeakComposition n α) (v : DigitBlocks n α)
    (i : Fin n) : ℕ :=
  let a := (exists_block_letter hα i).choose
  ((v a).val ((blockLabels hα a).symm ⟨i, (exists_block_letter hα i).choose_spec⟩)).val

/-- Reading a digit with any proof of block membership gives the same answer. -/
theorem joinDigits_of_mem (hα : IsWeakComposition n α) (v : DigitBlocks n α)
    {i : Fin n} {a : Fin k} (hi : i ∈ labelBlock n α a) :
    joinDigits hα v i = ((v a).val ((blockLabels hα a).symm ⟨i, hi⟩)).val := by
  obtain rfl := labelBlock_unique (exists_block_letter hα i).choose_spec hi
  rfl

/-- The concatenation satisfies exactly the two admissibility conditions. -/
theorem joinDigits_admissible (hα : IsWeakComposition n α) (v : DigitBlocks n α) :
    IsAdmissible α (joinDigits hα v) := by
  intro a
  constructor
  · intro i hi j hj hij
    rw [joinDigits_of_mem hα v hi, joinDigits_of_mem hα v hj]
    exact (v a).property ((blockLabels hα a).symm.monotone (show
      (⟨i, hi⟩ : ↥(labelBlock n α a)) ≤ ⟨j, hj⟩ from hij))
  · intro i hi
    rw [joinDigits_of_mem hα v hi]
    exact Nat.le_of_lt_succ (Fin.isLt _)

/-- Joining after splitting preserves every standard entry. -/
theorem join_splitDigits (hα : IsWeakComposition n α) (e : Admissible n α) :
    joinDigits hα (splitDigits hα e) = artinPowers e.val := by
  funext i
  obtain ⟨a, hi⟩ := exists_block_letter hα i
  rw [joinDigits_of_mem hα _ hi]
  simp only [splitDigits, OrderIso.apply_symm_apply]

/-- Splitting after joining preserves every individual block. -/
theorem split_joinDigits (hα : IsWeakComposition n α) (v : DigitBlocks n α) :
    splitDigits hα (admissibleOf hα (joinDigits_admissible hα v)) = v := by
  funext a
  apply Subtype.ext
  funext j
  apply Fin.ext
  change joinDigits hα v (blockLabels hα a j).val = _
  rw [joinDigits_of_mem hα _ (blockLabels hα a j).property]
  simp only [Subtype.coe_eta, OrderIso.symm_apply_apply]

/-- The product decomposition used in Theorem 4.8 and Corollary 4.9. -/
noncomputable def digitBlocksEquiv (hα : IsWeakComposition n α) :
    Admissible n α ≃ DigitBlocks n α where
  toFun := splitDigits hα
  invFun v := admissibleOf hα (joinDigits_admissible hα v)
  left_inv e := Subtype.ext (artinPowers_injective n (join_splitDigits hα e))
  right_inv := split_joinDigits hα

/-- Splitting the sum into the actual intervals preserves its value. -/
theorem sum_labelBlocks (hα : IsWeakComposition n α) (f : Fin n → ℕ) :
    (∑ i, f i) = ∑ a, ∑ j, f (blockLabels hα a j).val := by
  have hd : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (labelBlock n α) :=
    fun _ _ _ _ h => Finset.disjoint_left.mpr fun _ hi hj => h (labelBlock_unique hi hj)
  calc
    _ = ∑ a, ∑ i ∈ labelBlock n α a, f i := by
      rw [← Finset.sum_biUnion hd, labelBlocks_cover hα]
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_attach]
      exact ((blockLabels hα a).toEquiv.sum_comp (fun j => f j.val)).symm

/-- The weight of a vector is the sum of the block weights. -/
theorem admissibleWeight_eq_sum (hα : IsWeakComposition n α) (e : Admissible n α) :
    admissibleWeight e = ∑ a, blockWeight (digitBlocksEquiv hα e a) :=
  sum_labelBlocks hα (artinPowers e.val)

end LeanSF.QtKostka
