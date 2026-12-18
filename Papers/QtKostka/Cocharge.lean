module

public import Papers.QtKostka.RefinedSchur

/-!
# Tableau descents and standardization

Compare the positions of consecutive labels in reading order. An
inversion of those positions is exactly a rise to a higher row. Ties
of entries are resolved by the same order as for the original fillings.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalWords FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ}

/-- Descents on a tableau, indexed by the smaller label in zero-based notation. -/
noncomputable def tableauDes (x : SYT lam) : Finset (Fin (n-1)) :=
  Finset.univ.filter fun i =>
    rowAt lam (x.val.symm (left i)) < rowAt lam (x.val.symm (right i))

/-- The position of the second box is earlier exactly at a descent. -/
theorem mem_tableauDes (x : SYT lam) (i : Fin (n-1)) :
    i ∈ tableauDes x ↔ x.val.symm (right i) < x.val.symm (left i) := by
  rw [tableauDes, Finset.mem_filter, and_iff_right (Finset.mem_univ _), index_lt_iff]
  refine ⟨Or.inl, fun h => h.resolve_right ?_⟩
  rintro ⟨hr,hc⟩
  have he := x.property.1 hr hc
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
  exact (left_lt_right i).not_gt he

/-- Total of the forced increments in the cut sequence expansion for (93). -/
def descentWeight (A : Finset (Fin (n-1))) : ℕ := ∑ i ∈ A, (n - (i.val+1))

/-- The manuscript convention for the cocharge of a standard tableau. -/
noncomputable def cocharge (x : SYT lam) : ℕ := descentWeight (n := n) (tableauDes x)

/-- A proposed standardization is correct exactly when its consecutive
labels occur in the order of the actual ranks. -/
theorem standardize_adjacent_iff (w : Fin n → Fin k) (T : StandardWord n) :
    standardize w = T ↔
      ∀ i : Fin (n-1), standardize w (T.symm (left i)) < standardize w (T.symm (right i)) := by
  change standardize w = T ↔
    ∀ i, (standardize w ∘ T.symm) (left i) < (standardize w ∘ T.symm) (right i)
  rw [← strictMono_iff_adjacent]
  constructor
  · rintro rfl a b h
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact h
  · intro h
    apply Equiv.ext
    intro a
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, id_eq] using congrFun h.eq_id (T a)

/-- Standardization of a filling to a fixed tableau is the weak sequence
condition with strict rises forced at precisely its descents. -/
theorem standardize_eq_tableau_iff (w : Fin n → Fin k) (x : SYT lam) :
    standardize w = x.val ↔ IsOrdinary (tableauDes x) (w ∘ x.val.symm) := by
  rw [standardize_adjacent_iff, isOrdinary_iff_adjacent]
  apply forall_congr'
  intro i
  rw [standardize_lt, mem_tableauDes]
  simp only [Function.comp_apply]
  have hn := x.val.symm.injective.ne (left_lt_right i).ne
  constructor
  · rintro (h | ⟨h,hp⟩)
    · exact ⟨h.le, fun _ => h⟩
    · exact ⟨h.le, fun hh => (hp.not_gt hh).elim⟩
  · rintro ⟨h,hp⟩
    rcases h.lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h,lt_of_not_ge fun he => h.not_lt (hp (he.lt_of_ne hn.symm))⟩

end LeanSF.QtKostka
