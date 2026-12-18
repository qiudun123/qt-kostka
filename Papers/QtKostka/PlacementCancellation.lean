module

public import Papers.QtKostka.PlacementValues

/-!
# Cancellation at the discard step

A pair of equal entries in a block gives an actual fixed-point-free
involution on the refinements of the word. Thus the sum over refinements
is zero in the binary extension field, exactly as prescribed by discarding.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ} {a : Fin k} {i j : Fin n}

/-- Interchanging labels in one block preserves every block. -/
theorem blockPerm_swap (hi : i ∈ labelBlock n α a) (hj : j ∈ labelBlock n α a) :
    BlockPerm α (Equiv.swap i j) := by
  have he (b : Fin k) : i ∈ labelBlock n α b ↔ j ∈ labelBlock n α b :=
    ⟨fun h => labelBlock_unique hi h ▸ hj, fun h => labelBlock_unique hj h ▸ hi⟩
  intro b u
  by_cases h : u = i
  · rw [h, Equiv.swap_apply_left]
    exact he _
  by_cases h' : u = j
  · rw [h', Equiv.swap_apply_right]
    exact (he _).symm
  rw [Equiv.swap_apply_of_ne_of_ne h h']

/-- Cancellation applies to arbitrary nonnegative exponents, even outside the staircase. -/
theorem sum_refinements_repeated (μ : Nat.Partition n) (w : ContentWords n α)
    (e : Fin n → ℕ) (z : Color n) (he : ¬ BlockDistinct α e) :
    ∑ S ∈ allRefinements w, coloredMonomial μ e z S = 0 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : CharP (ColorField n) 2 := colorField_charP n
  obtain ⟨a, p, hp, q, hq, heq, hne⟩ := not_blockDistinct_iff.mp he
  apply Finset.sum_involution (fun T _ => switchLetters p q T)
  · intro T _
    have hh : coloredMonomial μ e z (switchLetters p q T) = coloredMonomial μ e z T :=
      congrArg (colorPower z * ·) (monomial_switch (readingValues μ) T e heq)
    rw [hh]
    exact CharTwo.add_self_eq_zero _
  · exact fun T _ _ => switchLetters_ne hne T
  · exact fun _ ht => mem_allRefinements.mpr
      ((mem_allRefinements.mp ht).blockPerm (blockPerm_swap hp hq))
  · exact fun T _ => switchLetters_twice _ _ _

/-- A pair of a sequence and a color, with no upper bound on its entries. -/
abbrev ColoredTerm (n : ℕ) := (Fin n → ℕ) × Color n

/-- Discard a term if entries repeat within a block. Otherwise place it in all ways. -/
noncomputable def outputResidues (μ : Nat.Partition n) (w : ContentWords n α)
    (p : ColoredTerm n) : List (Color n) :=
  if BlockDistinct α p.1 then placementResidues μ w p.1 p.2 else []

/-- The value of the resulting list accounts for all refinements in both cases. -/
theorem outputResidues_value (μ : Nat.Partition n) (w : ContentWords n α) (p : ColoredTerm n) :
    residueValue (outputResidues μ w p) =
      ∑ T ∈ allRefinements w, coloredMonomial μ p.1 p.2 T := by
  rw [outputResidues]
  split_ifs with h
  · exact placementValue_distinct _ _ _ _ h
  · rw [sum_refinements_repeated _ _ _ _ h, residueValue]
    rfl

/-- Evaluation of a multiset presented as a list. Repeated terms are separate summands. -/
noncomputable def termValue (μ : Nat.Partition n) (ps : List (ColoredTerm n)) :
    StandardWord n → ColorField n :=
  (ps.map fun p => coloredMonomial μ p.1 p.2).sum

/-- Concatenation adds values, including when both lists contain the same terms. -/
theorem termValue_append (μ : Nat.Partition n) (ps qs : List (ColoredTerm n)) :
    termValue μ (ps ++ qs) = termValue μ ps + termValue μ qs := by
  rw [termValue, List.map_append, List.sum_append]
  rfl

/-- The combined discard and placement rule for a whole list of terms. -/
theorem outputResidues_flatMap (μ : Nat.Partition n) (w : ContentWords n α)
    (ps : List (ColoredTerm n)) :
    residueValue (ps.flatMap (outputResidues μ w)) =
      ∑ T ∈ allRefinements w, termValue μ ps T := by
  induction ps with
  | nil => simp [termValue, residueValue]
  | cons p ps ih =>
    rw [List.flatMap_cons, residueValue, List.map_append, List.sum_append,
      ← residueValue, ← residueValue, outputResidues_value, ih]
    simp only [termValue, List.map_cons, List.sum_cons, Pi.add_apply, Finset.sum_add_distrib]

end LeanSF.QtKostka
