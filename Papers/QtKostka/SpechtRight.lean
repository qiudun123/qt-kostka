module

public import Papers.QtKostka.ReverseCell

/-!
# Conversion from right row modules to left modules

Reversal maps the left Specht subspace bijectively to the subspace
of right multiples. On these right classes each simple generator
acts by right multiplication, matching the convention in Section 4.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}

/-- Right multiplication induced on the ambient row quotient. -/
noncomputable def rowCellRight (lam : Nat.Partition n) (p : Hecke n (tau n)) :
    Module.End (ColorField n) (RowCellQuotient lam) :=
  (reverseCell lam).comp ((rowCellLeft lam (reverseHecke n (tau n) p)).comp (reverseCell lam))

/-- This is ordinary multiplication on the right, including at arbitrary representatives. -/
theorem rowCellRight_apply (lam : Nat.Partition n) (p q : Hecke n (tau n)) :
    rowCellRight lam p ((higherRowIdeal lam).mkQ q) = (higherRowIdeal lam).mkQ (q*p) := by
  change (higherRowIdeal lam).mkQ
    (reverseHecke n (tau n) (reverseHecke n (tau n) p * reverseHecke n (tau n) q)) = _
  rw [reverseHecke_mul, reverseHecke_twice, reverseHecke_twice]

/-- The inclusion of the reversed Specht space into the quotient. -/
noncomputable def rightSpechtMap (lam : Nat.Partition n) :
    SpechtSpace lam →ₗ[ColorField n] RowCellQuotient lam :=
  (reverseCell lam).comp (LinearMap.range (spechtCellMap lam)).subtype

/-- Its value on a cyclic representative. -/
theorem rightSpechtMap_class (lam : Nat.Partition n) (p : Hecke n (tau n)) :
    rightSpechtMap lam (spechtClass lam p) =
      (higherRowIdeal lam).mkQ (rowSymmetrizer n (partitionRow lam) (tau n) *
        reverseHecke n (tau n) p) := by
  change reverseCell lam (spechtClass lam p).val = _
  rw [spechtClass_val, reverseCell_apply, reverseHecke_mul, reverseHecke_rowSymmetrizer]

/-- The right Specht subspace is exactly the class of the principal right ideal. -/
theorem rightSpechtMap_range (lam : Nat.Partition n) (v : RowCellQuotient lam) :
    v ∈ LinearMap.range (rightSpechtMap lam) ↔ ∃ p : Hecke n (tau n),
      (higherRowIdeal lam).mkQ (rowSymmetrizer n (partitionRow lam) (tau n) * p) = v := by
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨q,rfl⟩ := spechtClass_surjective lam w
    exact ⟨_,(rightSpechtMap_class lam q).symm⟩
  · rintro ⟨p,rfl⟩
    exact ⟨spechtClass lam (reverseHecke n (tau n) p),by
      rw [rightSpechtMap_class, reverseHecke_twice]⟩

/-- Reversal identifies the two row modules bijectively. -/
noncomputable def spechtRightEquiv (lam : Nat.Partition n) :
    SpechtSpace lam ≃ₗ[ColorField n] LinearMap.range (rightSpechtMap lam) :=
  LinearEquiv.ofInjective (rightSpechtMap lam) (fun _ _ h =>
    Subtype.ext ((reverseCell_involutive lam).injective h))

/-- The convention of Section 4.1 for every simple generator on actual right classes. -/
theorem rightSpecht_generator (lam : Nat.Partition n) (i : Fin (n-1)) (v : SpechtSpace lam) :
    rightSpechtMap lam (spechtAction lam (generator n (tau n) i) v) =
      rowCellRight lam (generator n (tau n) i) (rightSpechtMap lam v) := by
  obtain ⟨p,rfl⟩ := spechtClass_surjective lam v
  have he : reverseHecke n (tau n) (generator n (tau n) i) = generator n (tau n) i :=
    congrArg MulOpposite.unop (reversal_generator n (tau n) i)
  rw [spechtAction_apply, rightSpechtMap_class, rightSpechtMap_class, reverseHecke_mul, he,
    rowCellRight_apply, mul_assoc]

end LeanSF.QtKostka
