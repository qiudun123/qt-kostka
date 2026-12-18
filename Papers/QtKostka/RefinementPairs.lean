module

public import Papers.QtKostka.PlacementCancellation

/-!
# Pairs in a sum over refinements

Identify a transversal by the order in which the two labels occur.
The doubling identity works before using the characteristic of the field.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ} {a : Fin k} {i j : Fin n}

/-- The ordered half contributes exactly half of the terms, with equal weights.
No division by two is involved. -/
theorem refinement_sum_twice {R : Type*} [Semiring R] (w : ContentWords n α)
    (hi : i ∈ labelBlock n α a) (hj : j ∈ labelBlock n α a) (hn : i ≠ j)
    (v : StandardWord n → R) (hv : ∀ T, v (switchLetters i j T) = v T) :
    ∑ T ∈ allRefinements w, v T =
      2 * ∑ T ∈ (allRefinements w).filter (fun T => T.symm i < T.symm j), v T := by
  have hp (T : StandardWord n) :
      (switchLetters i j T).symm i = T.symm j ∧ (switchLetters i j T).symm j = T.symm i := by
    simp [switchLetters]
  have hm (T : StandardWord n) (h : T ∈ allRefinements w) :
      switchLetters i j T ∈ allRefinements w :=
    mem_allRefinements.mpr ((mem_allRefinements.mp h).blockPerm (blockPerm_swap hi hj))
  rw [two_mul, ← Finset.sum_filter_add_sum_filter_not _ (fun T : StandardWord n =>
    T.symm i < T.symm j)]
  congr 1
  refine Finset.sum_bij' (fun T _ => switchLetters i j T) (fun T _ => switchLetters i j T)
    ?_ ?_ (fun T _ => switchLetters_twice _ _ _) (fun T _ => switchLetters_twice _ _ _)
    (fun T _ => (hv T).symm)
  · intro T ht
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp ht
    rw [Finset.mem_filter,(hp T).1,(hp T).2]
    exact ⟨hm T h,lt_of_le_of_ne (not_lt.mp h') (T.symm.injective.ne hn.symm)⟩
  · intro T ht
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp ht
    rw [Finset.mem_filter,(hp T).1,(hp T).2]
    exact ⟨hm T h,not_lt.mpr h'.le⟩

/-- The displayed factor of two in the discard computation, with the original weights. -/
theorem refinement_monomial_twice (μ : Nat.Partition n) (w : ContentWords n α)
    (hi : i ∈ labelBlock n α a) (hj : j ∈ labelBlock n α a) (hn : i < j)
    (e : Fin n → ℕ) (z : Color n) (he : e i = e j) :
    ∑ T ∈ allRefinements w, coloredMonomial μ e z T =
      2 * ∑ T ∈ (allRefinements w).filter (fun T => T.symm i < T.symm j),
        coloredMonomial μ e z T := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact refinement_sum_twice w hi hj hn.ne _ fun T =>
    congrArg (colorPower z * ·) (monomial_switch (readingValues μ) T e he)


end LeanSF.QtKostka
