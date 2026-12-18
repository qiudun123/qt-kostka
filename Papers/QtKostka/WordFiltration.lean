module

public import Papers.QtKostka.ColumnLower

/-!
# The length filtration on a permutation module

The cutoff is exclusive so that the zero step contains no basis
vectors. Each generator increases the cutoff by at most one.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : Module.Basis (ContentWords n α) K V} {U : Fin (n-1) → Module.End K V}
    {t : K} {w : ContentWords n α} {v : V} {d : ℕ}

/-- The span of all words of inversion length strictly less than d. -/
def wordFilter (B : Module.Basis (ContentWords n α) K V) (d : ℕ) : Submodule K V :=
  Submodule.span K {v | ∃ w : ContentWords n α, ordinaryInversions w.val < d ∧ v = B w}

/-- A basis vector belongs at every cutoff exceeding its inversion length. -/
theorem wordFilter_basis (B : Module.Basis (ContentWords n α) K V)
    (hw : ordinaryInversions w.val < d) : B w ∈ wordFilter B d :=
  Submodule.subset_span ⟨w,hw,rfl⟩

/-- The sorted vector starts at length zero. -/
theorem wordFilter_sorted (hα : IsWeakComposition n α) (B : Module.Basis (ContentWords n α) K V) :
    B (sortedContent hα) ∈ wordFilter B 1 := by
  apply wordFilter_basis
  rw [ordinaryInversions_eq_zero_iff.mpr (sortedContent_monotone hα)]
  exact Nat.zero_lt_one

/-- Increasing the allowed length can only enlarge the span. -/
theorem wordFilter_mono (B : Module.Basis (ContentWords n α) K V) :
    Monotone (wordFilter B) := by
  intro a b hab
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact wordFilter_basis B (hx.trans_le hab)

/-- An adjacent exchange increases length by at most one in every case. -/
theorem wordStep_bound (i : Fin (n-1)) (w : ContentWords n α) :
    ordinaryInversions (wordStep i w).val ≤ ordinaryInversions w.val + 1 := by
  rcases lt_trichotomy (w.val (smallLetter i)) (w.val (largeLetter i)) with hr | he | hf
  · exact (wordStep_rise hr).le
  · rw [wordStep_equal he]
    exact Nat.le_succ _
  · exact (wordStep_less hf).le.trans (Nat.le_succ _)

/-- The length estimate of the proof of Theorem 5.4 on a single word vector. -/
theorem IsWordAction.generator_length (h : IsWordAction B t U) (i : Fin (n-1))
    (hw : ordinaryInversions w.val < d) : U i (B w) ∈ wordFilter B (d+1) := by
  have hm : B w ∈ wordFilter B (d+1) := wordFilter_basis B (hw.trans (Nat.lt_succ_self _))
  have hs : B (wordStep i w) ∈ wordFilter B (d+1) :=
    wordFilter_basis B ((wordStep_bound i w).trans_lt (Nat.succ_lt_succ hw))
  rw [h i w, wordRule]
  split_ifs
  · exact hs
  · exact Submodule.smul_mem _ _ hm
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ hm) (Submodule.smul_mem _ _ hs)

/-- The estimate extends to all vectors in a length step. -/
theorem IsWordAction.generator_filter (h : IsWordAction B t U)
    (i : Fin (n-1)) (hv : v ∈ wordFilter B d) : U i v ∈ wordFilter B (d+1) := by
  have hl : wordFilter B d ≤ (wordFilter B (d+1)).comap (U i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact h.generator_length i hx
  exact hl hv

end LeanSF.QtKostka
