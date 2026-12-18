module

public import Papers.QtKostka.ReverseRegular

/-!
# Reversal of the row quotient

The standard row element is fixed and the higher row ideal is
preserved. Thus the original reversal descends to the quotient
and exchanges left and right multiples of the row vector.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}

/-- The row subgroup is closed under inversion, so reversal fixes the row sum. -/
theorem reverseHecke_rowSymmetrizer {R : Type*} [CommRing R] {k : ℕ}
    (n : ℕ) (α : Fin k → ℕ) (t : R) :
    reverseHecke n t (rowSymmetrizer n α t) = rowSymmetrizer n α t := by
  rw [rowSymmetrizer, map_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.inv (StandardWord n))]
  apply Finset.sum_congr rfl
  intro σ _
  change _ = if BlockPerm α σ.symm then regularBasis n t σ.symm else 0
  have hh : BlockPerm α σ.symm ↔ BlockPerm α σ := ⟨fun h => h.symm,fun h => h.symm⟩
  simp only [hh]
  split_ifs
  · exact reverseHecke_regularBasis t σ
  exact map_zero _

/-- Stability of the higher row ideal under the actual anti-involution. -/
theorem reverseHecke_higher {p : Hecke n (tau n)} (h : p ∈ higherRowIdeal lam) :
    reverseHecke n (tau n) p ∈ higherRowIdeal lam := by
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨μ,hm,a,b,rfl⟩ := hp
    rw [reverseHecke_mul, reverseHecke_mul, reverseHecke_rowSymmetrizer, ← mul_assoc]
    exact higherRowIdeal_mem hm _ _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

/-- The reversal map in the ambient quotient. -/
noncomputable def reverseCell (lam : Nat.Partition n) :
    Module.End (ColorField n) (RowCellQuotient lam) :=
  (higherRowIdeal lam).mapQ _ (reverseHecke n (tau n)) (fun _ h => reverseHecke_higher h)

/-- Action on representatives. -/
theorem reverseCell_apply (lam : Nat.Partition n) (p : Hecke n (tau n)) :
    reverseCell lam ((higherRowIdeal lam).mkQ p) =
      (higherRowIdeal lam).mkQ (reverseHecke n (tau n) p) := rfl

/-- Reversal on the ambient quotient is involutive. -/
theorem reverseCell_involutive (lam : Nat.Partition n) : Function.Involutive (reverseCell lam) := by
  intro v
  obtain ⟨p,rfl⟩ := (higherRowIdeal lam).mkQ_surjective v
  rw [reverseCell_apply, reverseCell_apply, reverseHecke_twice]

end LeanSF.QtKostka
