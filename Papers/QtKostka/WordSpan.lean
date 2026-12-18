module

public import Papers.QtKostka.WordExtension

/-!
# Spanning by the extended family

For each old basis element we first recover all low powers times that
element. Linearity then allows any prefix coefficient. Monic reduction
proves the reverse inclusion in the equality of spans.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Submodule

variable {n b L : ℕ} {y : Fin n → ℤ} {K : Type*} [Field K] {t : K}
  {F : (Fin b → Fin n) → WordFn n b K}

/-- One fixed indexing prefix supplies all powers of exponent below n times F_u. -/
theorem prefix_power_mem_extension_span (L : ℕ) (y : Fin n → ℤ) (t : K)
    (F : (Fin b → Fin n) → WordFn n b K) (u : Fin b → Fin n) {e : ℕ} (he : e < n) :
    prefixPull n b K (F u) * wordCoord n t (Fin.last b) ^ e ∈
      span (MvPolynomial (Fin n) K) (Set.range (firstExtension L y t F)) := by
  let x := wordCoord n t (Fin.last b)
  let w := prefixPull n b K (F u)
  have h : w * x ^ e ∈
      span (MvPolynomial (Fin n) K) (Set.range fun a : Fin n => w * x ^ a.val) :=
    subset_span ⟨⟨e, he⟩, rfl⟩
  rw [← blockPolynomial_span L y t (wordContent u) w x] at h
  refine span_mono ?_ h
  rintro _ ⟨i, rfl⟩
  exact ⟨snocWord u i, firstExtension_snoc L y t F u i⟩

/-- Linear combinations of the old family are allowed as prefix coefficients. -/
theorem linear_power_mem_extension_span (L : ℕ) (y : Fin n → ℤ) (t : K)
    {f : WordFn n b K} (hf : f ∈ span (MvPolynomial (Fin n) K) (Set.range F))
    {e : ℕ} (he : e < n) :
    prefixPull n b K f * wordCoord n t (Fin.last b) ^ e ∈
      span (MvPolynomial (Fin n) K) (Set.range (firstExtension L y t F)) := by
  induction hf using span_induction with
  | mem f h =>
    obtain ⟨u, rfl⟩ := h
    exact prefix_power_mem_extension_span _ _ _ _ _ he
  | zero => rw [map_zero, zero_mul]; exact zero_mem _
  | add f g _ _ hf hg => rw [map_add, add_mul]; exact add_mem hf hg
  | smul a f _ hf => rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ _ hf

/-- The extended family spans the entire word algebra whenever the old one spans. -/
theorem firstExtension_span (hn : 0 < n) (L : ℕ) (y : Fin n → ℤ)
    (hf : span (MvPolynomial (Fin n) K) (Set.range F) = (wordAlgebra n b t).toSubmodule) :
    span (MvPolynomial (Fin n) K) (Set.range (firstExtension L y t F)) =
      (wordAlgebra n (b+1) t).toSubmodule := by
  have hm (u : Fin b → Fin n) : F u ∈ wordAlgebra n b t := by
    change F u ∈ (wordAlgebra n b t).toSubmodule
    rw [← hf]
    exact subset_span (Set.mem_range_self u)
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨w, rfl⟩
    exact firstExtension_mem hm L y w
  · intro f h
    obtain ⟨g, rfl⟩ := (wordAlgebra_last_iff hn).mp h
    apply Submodule.sum_mem
    intro e he
    apply linear_power_mem_extension_span L y t _ (Finset.mem_range.mp he)
    rw [hf]
    exact (g e).property

end LeanSF.QtKostka
