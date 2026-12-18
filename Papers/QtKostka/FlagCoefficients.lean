module

public import Papers.QtKostka.FlagValues

/-!
# Coefficients in the evaluated block basis

The coordinates below are indexed by all admissible exponents. The
coefficients outside the degree bound are set to zero. Even for a
negative cutoff the formula is the actual basis expansion.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ} {μ : Nat.Partition n} {s : ℤ}

/-- The block basis agrees as a function with the explicit block evaluation. -/
theorem blockBasis_function (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (s : ℤ) (e : ↥(lowAdmissible n s α)) :
    (fillingBlockBasis μ hα false s e).val = blockValue μ e.val :=
  funext (fillingBlockBasis_apply μ hα false s e)

/-- Each permitted linear combination belongs to the indicated invariant space. -/
theorem sum_blockValue_mem (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (s : ℤ) (c : Admissible n α → ColorField n) :
    (∑ e ∈ lowAdmissible n s α, c e • blockValue μ e) ∈ invariantPolynomials μ s α := by
  apply Submodule.sum_mem
  intro e he
  apply Submodule.smul_mem
  rw [← blockBasis_function μ hα s ⟨e,he⟩]
  exact (fillingBlockBasis μ hα false s ⟨e,he⟩).property

/-- Expand a polynomial invariant in the actual basis from Theorem 4.8. -/
theorem exists_block_coefficients (hα : IsWeakComposition n α)
    {f : StandardWord n → ColorField n} (hf : f ∈ invariantPolynomials μ s α) :
    ∃ c : Admissible n α → ColorField n,
      (∑ e ∈ lowAdmissible n s α, c e • blockValue μ e) = f := by
  let b := fillingBlockBasis μ hα false s
  let v : invariantPolynomials μ s α := ⟨f,hf⟩
  let c := fun e : Admissible n α =>
    if he : e ∈ lowAdmissible n s α then b.repr v ⟨e,he⟩ else 0
  refine ⟨c, ?_⟩
  rw [Finset.sum_subtype _ (p := fun e => e ∈ lowAdmissible n s α) (fun _ => Iff.rfl)]
  have he := congrArg (blockInvariants α (tau n) (fillingOperator μ false) (fillingSpace μ s)).subtype (b.sum_repr v)
  rw [map_sum] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro e _
  have hc : c e.val = b.repr v e := dite_eq_left e.property
  rw [hc, map_smul, Submodule.subtype_apply]
  exact congrArg (b.repr v e • ·) (blockBasis_function μ hα s e).symm

/-- The two degree bounds forced by the column costs. -/
theorem flagValues_mem (μ : Nat.Partition n) {lam : Nat.Partition n}
    {S : Finset (TableColumn lam)} (hs : S ⊆ lowColumns lam s) :
    lowerValues μ S ∈ fillingSpace μ (s-1) ∧
      upperValues μ S ∈ invariantPolynomials μ s (partitionRow lam.conjugate) := by
  rw [lowerValues_by_index μ hs, upperValues_by_index μ hs]
  constructor
  · rw [← blockInvariants_ones μ false (s-1)]
    exact sum_blockValue_mem μ (onesContent_total n) (s-1) (fun e => columnCoefficient S (.inl e))
  · exact sum_blockValue_mem μ (rows_total lam.conjugate) s (fun e => columnCoefficient S (.inr e))

/-- At cutoff zero the lower polynomial function vanishes identically. -/
theorem lowerValues_zero (μ : Nat.Partition n) {lam : Nat.Partition n}
    {S : Finset (TableColumn lam)} (hs : S ⊆ lowColumns lam 0) :
    lowerValues μ S = 0 := by
  have h := (flagValues_mem μ hs).1
  rw [fillingSpace_neg μ (by decide : (0:ℤ)-1 < 0), Submodule.mem_bot] at h
  exact h

end LeanSF.QtKostka
