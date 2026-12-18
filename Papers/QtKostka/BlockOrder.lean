module

public import Papers.QtKostka.WordBlocks

/-!
# Uniqueness of the sorted word in a block orbit

We use the same permutations of label intervals as in the definition
of the block monomials. No bound on the letters relative to a block
endpoint is imposed.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}
    {w v : ContentWords n α}

/-- The orbit relation on words, with only permutations internal to the given blocks. -/
def WordRearranges (β : Fin l → ℕ) (w v : ContentWords n α) : Prop :=
  Rearranges β (Fin.val ∘ w.val) (Fin.val ∘ v.val)

/-- Evaluation of the orbit condition as an equality of the letters themselves. -/
theorem wordRearranges_iff :
    WordRearranges β w v ↔ ∃ σ : StandardWord n, BlockPerm β σ ∧
      ∀ i, v.val i = w.val (σ i) := by
  simp only [WordRearranges, Rearranges, Function.comp_apply, Fin.val_inj]

/-- A word is its own rearrangement. -/
theorem wordRearranges_refl (β : Fin l → ℕ) (w : ContentWords n α) :
    WordRearranges β w w := rearranges_refl _ _

/-- Undo a permutation within blocks. -/
theorem WordRearranges.symm (h : WordRearranges β w v) : WordRearranges β v w :=
  Rearranges.symm h

/-- Compose two permutations within the same blocks. -/
theorem WordRearranges.trans {z : ContentWords n α} (h : WordRearranges β w v)
    (h' : WordRearranges β v z) : WordRearranges β w z :=
  Rearranges.trans h h'

/-- A simple exchange internal to β preserves the orbit. -/
theorem wordRearranges_step (w : ContentWords n α) {i : Fin (n-1)} (hi : Internal β i) :
    WordRearranges β w (wordStep i w) := by
  obtain ⟨a,hs,hl⟩ := hi
  exact wordRearranges_iff.mpr ⟨_,blockPerm_swap hs hl,fun _ => rfl⟩

/-- Compare the initial intervals consisting of letters at most the given letter. -/
theorem WordRearranges.le (h : WordRearranges β w v) (hw : BlockWeak β w.val)
    (hv : BlockWeak β v.val) (hβ : IsWeakComposition n β) (i : Fin n) :
    v.val i ≤ w.val i := by
  by_contra! hlt
  obtain ⟨a, hi⟩ := exists_block_letter hβ i
  obtain ⟨σ, hs, he⟩ := wordRearranges_iff.mp h
  let s := (labelBlock n β a).filter fun j => w.val j ≤ w.val i
  let t := (labelBlock n β a).filter fun j => v.val j ≤ w.val i
  have hsub : t ⊂ s := by
    constructor
    · intro j hj
      obtain ⟨hj, hj'⟩ := Finset.mem_filter.mp hj
      have hl : j < i := lt_of_not_ge fun hle => hlt.not_ge ((hv a hi hj hle).trans hj')
      exact Finset.mem_filter.mpr ⟨hj, hw a hj hi hl.le⟩
    · intro hs
      exact hlt.not_ge (Finset.mem_filter.mp (hs (show i ∈ s from
        Finset.mem_filter.mpr ⟨hi, le_rfl⟩))).2
  apply (Finset.card_lt_card hsub).not_ge
  apply Finset.card_le_card_of_injOn σ.symm _ σ.symm.injective.injOn
  intro j hj
  obtain ⟨hj, hj'⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨(hs.symm a j).mp hj, by rw [he, Equiv.apply_symm_apply]; exact hj'⟩

/-- Among rearrangements there is at most one weakly increasing word. -/
theorem WordRearranges.eq (h : WordRearranges β w v) (hw : BlockWeak β w.val)
    (hv : BlockWeak β v.val) (hβ : IsWeakComposition n β) : w = v :=
  Subtype.ext (funext fun i => le_antisymm (h.symm.le hv hw hβ i) (h.le hw hv hβ i))

end LeanSF.QtKostka
