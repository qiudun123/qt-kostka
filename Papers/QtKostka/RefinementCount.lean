module

public import Papers.QtKostka.UpperCertificate

/-!
# Counting the refinements of a word

Identify the fiber over a word with permutations preserving the label
blocks. This gives a test for a complete list using its length, without
enumerating arbitrary maps on the positions.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- Refinements are in bijection with the permutations internal to the blocks. -/
theorem allRefinements_card (w : ContentWords n α) :
    (allRefinements w).card = (Finset.univ.filter (BlockPerm (n := n) α)).card := by
  let T := standardize w.val
  have hT : IsRefinement α w.val T := standardize_refines w.property
  apply Finset.card_bij (fun U _ => T.symm.trans U)
  · intro U h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,refinement_blockPerm hT (mem_allRefinements.mp h)⟩
  · intro U _ V _ he
    apply Equiv.ext
    intro i
    simpa using DFunLike.congr_fun he (T i)
  · intro σ hs
    exact ⟨T.trans σ, mem_allRefinements.mpr (hT.blockPerm (Finset.mem_filter.mp hs).2),
      by ext i; simp⟩

/-- Multiplying the common fiber size by the number of words counts every permutation. -/
theorem allRefinements_mul (ha : IsWeakComposition n α) (w : ContentWords n α) :
    (allRefinements w).card * (n.factorial / ∏ i, (α i).factorial) = n.factorial := by
  let f (T : StandardWord n) : ContentWords n α :=
    ⟨underlyingWord ha T,underlyingWord_content ha T⟩
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := f)
    (fun _ _ => Finset.mem_univ _)
  have hh (u : ContentWords n α) : Finset.univ.filter (fun T => f T = u) = allRefinements u := by
    ext T
    rw [Finset.mem_filter,and_iff_right (Finset.mem_univ _),mem_allRefinements]
    constructor
    · rintro rfl
      exact underlyingWord_refines ha T
    · intro hu
      exact Subtype.ext (hu.underlying_eq ha)
  simp only [hh,allRefinements_card,Finset.sum_const,smul_eq_mul,Finset.card_univ,
    card_contentWords ha,StandardWord,Fintype.card_perm,Fintype.card_fin] at h
  rw [allRefinements_card,mul_comm]
  exact h.symm

/-- Exhaustiveness and accuracy follow from the size and distinct valid rows. -/
theorem lists_of_refinement_count (ha : IsWeakComposition n α) (w : ContentWords n α)
    (s : List (Fin n → Fin n)) (hn : s.Nodup)
    (hm : ∀ g ∈ s, (∀ i j, g i = g j → i = j) ∧ ∀ i, g i ∈ labelBlock n α (w.val i))
    (hc : s.length * (n.factorial / ∏ i, (α i).factorial) = n.factorial) :
    ListsRefinements w s := by
  let e : StandardWord n ↪ (Fin n → Fin n) := ⟨fun T => T, fun _ _ h => Equiv.ext (congrFun h)⟩
  have he : s.toFinset ⊆ (allRefinements w).map e := by
    intro g hg
    obtain ⟨hi,hb⟩ := hm g (List.mem_toFinset.mp hg)
    let U := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun i j => hi i j,rfl⟩)
    exact Finset.mem_map.mpr ⟨U,mem_allRefinements.mpr (refinement_iff_mem.mpr hb),rfl⟩
  have ht := allRefinements_mul ha w
  have hp : 0 < n.factorial / ∏ i, (α i).factorial := by
    rw [← card_contentWords ha]
    exact Fintype.card_pos_iff.mpr ⟨w⟩
  have heq := Finset.eq_of_subset_of_card_le he (by
    rw [Finset.card_map,List.toFinset_card_of_nodup hn]
    exact le_of_eq (Nat.eq_of_mul_eq_mul_right hp (ht.trans hc.symm)))
  refine ⟨hn,fun g => ⟨fun h => ⟨fun i j => (hm _ h).1 i j,(hm _ h).2⟩,?_⟩⟩
  rintro ⟨hi,hb⟩
  rw [← List.mem_toFinset,heq]
  let U := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,rfl⟩)
  exact Finset.mem_map.mpr ⟨U,mem_allRefinements.mpr (refinement_iff_mem.mpr hb),rfl⟩

end LeanSF.QtKostka
