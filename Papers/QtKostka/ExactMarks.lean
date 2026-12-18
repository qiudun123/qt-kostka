module

public import Papers.QtKostka.StaircaseWords

/-!
# Cancellation for exact marked sets

A zero sum on every set of prescribed marks gives a zero sum on
every set of exact marks by downward induction. No restriction on
the set of realizable marks is needed.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {α β : Type*} {s : Finset α} {f : α → ℚ}

/-- Reassemble a finite sum from zero sums over all fibers. -/
theorem zero_of_fiber_sums [DecidableEq β] (m : α → β)
    (h : ∀ y, ∑ x ∈ s.filter (fun x => m x = y), f x = 0) :
    ∑ x ∈ s, f x = 0 := by
  have ht : ∀ x ∈ s, m x ∈ s.image m := fun x hx => Finset.mem_image_of_mem m hx
  rw [← Finset.sum_fiberwise_of_maps_to ht]
  exact Finset.sum_eq_zero fun y _ => h y

/-- Exact incidence from upper incidence by downward induction. -/
theorem zero_exact_marks [Fintype β] [DecidableEq β] (m : α → Finset β)
    (h : ∀ T, ∑ x ∈ s.filter (fun x => T ⊆ m x), f x = 0) (T : Finset β) :
    ∑ x ∈ s.filter (fun x => m x = T), f x = 0 := by
  refine Finset.strongDownwardInductionOn (n := Fintype.card β)
    (p := fun U => ∑ x ∈ s.filter (fun x => m x = U), f x = 0) T ?_
    (Finset.card_le_univ _)
  intro U ih _
  have he := h U
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun x => m x = U)] at he
  have ha : (s.filter (fun x => U ⊆ m x)).filter (fun x => m x = U) =
      s.filter (fun x => m x = U) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ le_rfl⟩,h.2⟩⟩
  rw [ha] at he
  suffices ∑ x ∈ (s.filter (fun x => U ⊆ m x)).filter (fun x => ¬m x = U), f x = 0 by
    rwa [this,add_zero] at he
  apply zero_of_fiber_sums m
  intro V
  by_cases hv : U ⊂ V
  · have heq : ((s.filter (fun x => U ⊆ m x)).filter (fun x => ¬m x = U)).filter
        (fun x => m x = V) = s.filter (fun x => m x = V) := by
      ext x
      simp only [Finset.mem_filter]
      refine ⟨fun h => ⟨h.1.1.1,h.2⟩,?_⟩
      rintro ⟨hx,hx'⟩
      rw [hx']
      exact ⟨⟨⟨hx,hv.1⟩,fun h => hv.2 (h ▸ le_rfl)⟩,rfl⟩
    rw [heq]
    exact ih (Finset.card_le_univ _) hv
  · apply Finset.sum_eq_zero
    intro x hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨⟨⟨_,h₁⟩,h₂⟩,rfl⟩ := hx
    exact (hv ⟨h₁,fun h₃ => h₂ (Finset.Subset.antisymm h₃ h₁)⟩).elim

/-- A sign-reversing involution cancels even if some terms have zero coefficient. -/
theorem zero_of_sign_flip (g : α → α) (hg : ∀ x ∈ s, g x ∈ s)
    (hi : ∀ x ∈ s, g (g x) = x) (hf : ∀ x ∈ s, f (g x) = -f x) :
    ∑ x ∈ s, f x = 0 := by
  have hz : ∑ x ∈ s, f x = -∑ x ∈ s, f x := by
    rw [← Finset.sum_neg_distrib]
    symm
    exact Finset.sum_bij (fun x _ => g x) hg
      (fun x hx y hy he => (hi x hx).symm.trans ((congrArg g he).trans (hi y hy)))
      (fun x hx => ⟨g x,hg x hx,hi x hx⟩) fun x hx => (hf x hx).symm
  have hz' : (2 : ℚ) * (∑ x ∈ s, f x) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hz
  exact (mul_eq_zero.mp hz').resolve_left (by decide)

end LeanSF.QtKostka
