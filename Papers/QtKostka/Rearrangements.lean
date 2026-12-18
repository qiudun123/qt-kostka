module

public import Papers.QtKostka.DegreeLevels

/-!
# Distinct rearrangements within blocks

A permutation acts on all labels and preserves every label interval.
We retain the resulting vectors themselves. Thus repetitions of a digit
produce no multiplicity, including over the field of characteristic two.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ} {σ ρ : StandardWord n} {e f g : Fin n → ℕ}

/-- A permutation of the labels respecting every block. -/
def BlockPerm (α : Fin k → ℕ) (σ : StandardWord n) : Prop :=
  ∀ a i, i ∈ labelBlock n α a ↔ σ i ∈ labelBlock n α a

/-- The inverse preserves each block too. -/
theorem BlockPerm.symm (h : BlockPerm α σ) : BlockPerm α σ.symm := by
  intro a i
  simpa only [Equiv.apply_symm_apply] using (h a (σ.symm i)).symm

/-- The composite transports a label within the original block. -/
theorem BlockPerm.trans (h : BlockPerm α σ) (hr : BlockPerm α ρ) :
    BlockPerm α (σ.trans ρ) := fun a i => (h a i).trans (hr a (σ i))

/-- Any two refinements of a word are related by such a permutation. -/
theorem refinement_blockPerm {w : Fin n → Fin k} {S T : StandardWord n}
    (hs : IsRefinement α w S) (ht : IsRefinement α w T) :
    BlockPerm α (S.symm.trans T) := by
  intro a i
  have h := refinement_iff_mem.mp hs (S.symm i)
  rw [Equiv.apply_symm_apply] at h
  have h' := refinement_iff_mem.mp ht (S.symm i)
  exact ⟨fun hi => labelBlock_unique h hi ▸ h', fun hi => labelBlock_unique h' hi ▸ h⟩

/-- Rearrangement within each block as used in (47). -/
def Rearranges (α : Fin k → ℕ) (e f : Fin n → ℕ) : Prop :=
  ∃ σ : StandardWord n, BlockPerm α σ ∧ ∀ i, f i = e (σ i)

/-- An exponent vector always occurs in its own orbit. -/
theorem rearranges_refl (α : Fin k → ℕ) (e : Fin n → ℕ) : Rearranges α e e :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl, fun _ => rfl⟩

/-- Undo a rearrangement. -/
theorem Rearranges.symm (h : Rearranges α e f) : Rearranges α f e := by
  obtain ⟨σ, hs, he⟩ := h
  exact ⟨σ.symm, hs.symm, fun i => by rw [he, Equiv.apply_symm_apply]⟩

/-- Transitivity for rearrangements of arbitrary integer vectors. -/
theorem Rearranges.trans (h : Rearranges α e f) (h' : Rearranges α f g) :
    Rearranges α e g := by
  obtain ⟨σ, hs, he⟩ := h
  obtain ⟨ρ, hr, hf⟩ := h'
  exact ⟨ρ.trans σ, hr.trans hs, fun i => (hf i).trans (he _)⟩

/-- A rearrangement preserves total degree. -/
theorem Rearranges.weight (h : Rearranges α e f) : exponentSum f = exponentSum e := by
  obtain ⟨σ, _, he⟩ := h
  exact (Finset.sum_congr rfl fun i _ => he i).trans (Equiv.sum_comp σ e)

/-- Individual exponents retain the sharper block bound. -/
theorem Rearranges.bound (h : Rearranges α e f) (he : IsAdmissible α e)
    {a : Fin k} {i : Fin n} (hi : i ∈ labelBlock n α a) : f i ≤ n - blockEnd α a := by
  obtain ⟨σ, hs, hf⟩ := h
  exact (hf i).trans_le ((he a).2 _ ((hs a i).mp hi))

/-- Every distinct rearrangement, even before choosing a finite index,
fits the staircase of the orbit basis. -/
theorem Rearranges.artin_bound (h : Rearranges α e f) (he : IsAdmissible α e)
    (hα : IsWeakComposition n α) (i : Fin n) : f i < n - i.val := by
  obtain ⟨a, hi⟩ := exists_block_letter hα i
  have hh := h.bound he hi
  have hl := (mem_labelBlock.mp hi).2
  have hn := blockEnd_le hα a
  omega

/-- Comparing initial intervals of entries recovers a sorted vector uniquely. -/
theorem Rearranges.le (h : Rearranges α e f) (he : IsAdmissible α e)
    (hf : IsAdmissible α f) (hα : IsWeakComposition n α) (i : Fin n) : f i ≤ e i := by
  by_contra! hlt
  obtain ⟨a, hi⟩ := exists_block_letter hα i
  obtain ⟨σ, hs, hv⟩ := h
  let s := (labelBlock n α a).filter fun j => e j ≤ e i
  let t := (labelBlock n α a).filter fun j => f j ≤ e i
  have hsub : t ⊂ s := by
    constructor
    · intro j hj
      obtain ⟨hj, hv⟩ := Finset.mem_filter.mp hj
      have hl : j < i := lt_of_not_ge fun hle => hlt.not_ge (((hf a).1 hi hj hle).trans hv)
      exact Finset.mem_filter.mpr ⟨hj, (he a).1 hj hi hl.le⟩
    · intro hs
      exact hlt.not_ge (Finset.mem_filter.mp (hs (show i ∈ s from
        Finset.mem_filter.mpr ⟨hi, le_rfl⟩))).2
  apply (Finset.card_lt_card hsub).not_ge
  apply Finset.card_le_card_of_injOn σ.symm _ σ.symm.injective.injOn
  intro j hj
  obtain ⟨hj, he⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨(hs.symm a j).mp hj, by rw [hv, Equiv.apply_symm_apply]; exact he⟩

/-- The weakly increasing representative within every block is unique. -/
theorem Rearranges.eq (h : Rearranges α e f) (he : IsAdmissible α e)
    (hf : IsAdmissible α f) (hα : IsWeakComposition n α) : e = f :=
  funext fun i => le_antisymm (h.symm.le hf he hα i) (h.le he hf hα i)

/-- The actual set of distinct exponents in formula (47). -/
noncomputable def rearrangements (e : Admissible n α) : Finset (ArtinExponent n) :=
  Finset.univ.filter fun u => Rearranges α (artinPowers e.val) (artinPowers u)

/-- Membership involves no choice of enumeration of permutations. -/
theorem mem_rearrangements {e : Admissible n α} {u : ArtinExponent n} :
    u ∈ rearrangements e ↔ Rearranges α (artinPowers e.val) (artinPowers u) := by
  simp only [rearrangements, Finset.mem_filter, Finset.mem_univ, true_and]

/-- No rearrangement is lost through the finite encoding. -/
theorem rearrangements_complete (hα : IsWeakComposition n α) (e : Admissible n α)
    (h : Rearranges α (artinPowers e.val) f) :
    ∃ u ∈ rearrangements e, artinPowers u = f :=
  ⟨fun i => ⟨f i, h.artin_bound e.property hα i⟩, mem_rearrangements.mpr h, rfl⟩

/-- The encoding is injective, so a digit vector contributes at most once. -/
theorem artinPowers_injective (n : ℕ) : Function.Injective (artinPowers (n := n)) :=
  fun _ _ h => funext fun i => Fin.ext (congrFun h i)

/-- Distinct admissible indices have disjoint supports. -/
theorem rearrangements_unique (hα : IsWeakComposition n α) {e f : Admissible n α}
    {u : ArtinExponent n} (he : u ∈ rearrangements e) (hf : u ∈ rearrangements f) :
    e = f := by
  have h := (mem_rearrangements.mp he).trans (mem_rearrangements.mp hf).symm
  exact Subtype.ext (artinPowers_injective n (h.eq e.property f.property hα))

end LeanSF.QtKostka
