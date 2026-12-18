module

public import Papers.QtKostka.SegmentWord

/-!
# Specialization along segments

The ground polynomial variables are sent to the box values. Vertical
adjacency increases the column label by one, exactly matching the powers
in the successive occurrences of a letter.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial

variable {n : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)} {T : StandardWord n} {i : Fin n}

/-- Specialization ψ of (A.6) as a homomorphism of algebras over the color field. -/
noncomputable def segmentEval (μ : Nat.Partition n) :
    MvPolynomial (Fin n) (ColorField n) →ₐ[ColorField n] ColorField n :=
  aeval (readingValues μ)

/-- The independent variable for box k specializes to τ raised to its column label. -/
theorem segmentEval_X (μ : Nat.Partition n) (k : Fin n) :
    segmentEval μ (X k) = tau n ^ boxLabel (reading μ k) := aeval_X _ _

/-- The label of the lower cell is one more than the label of the upper cell. -/
theorem boxLabel_lower (hi : i ∈ descentDomain μ) :
    boxLabel (reading μ (lower μ i)) = boxLabel (reading μ i) + 1 := by
  have hr := mem_descentDomain.mp hi
  rw [lower, dite_eq_left hr, Equiv.apply_symm_apply]
  exact boxLabel_below _ hr

/-- The label at any depth is the top label plus the depth. -/
theorem segmentDepth_label (μ : Nat.Partition n) (D : Finset (Fin n)) (j : Fin n) :
    boxLabel (reading μ (segmentTop μ D j)) + segmentDepth μ D j =
      boxLabel (reading μ j) := by
  apply segment_induction μ D _ _ j
  · intro k hk
    rw [segmentDepth_top hk, hk, add_zero]
  · intro k hd hn ih
    rw [segmentDepth_lower hd hn, ← (top_lower_eq_iff hd).mpr hn, ← add_assoc,
      ih, boxLabel_lower hd]

/-- The actual reading values are pairwise distinct. -/
theorem readingValues_injective (μ : Nat.Partition n) : Function.Injective (readingValues μ) :=
  (boxValue_injective μ).comp (reading μ).injective

variable [Fact (Irreducible (colorPolynomial n))]

/-- The image of any prospective occurrence has the expected exponent. -/
theorem segmentEval_nextValue (μ : Nat.Partition n) (γ : Fin n → ℕ) (k : Fin n) :
    segmentEval μ (nextValue (tau n) γ k) = tau n ^ (boxLabel (reading μ k) + γ k) := by
  rw [nextValue, map_mul, segmentEval_X, pow_add, mul_comm]
  rw [segmentEval, aeval_C]
  rfl

/-- Any cuts including all descents give the original position value at every entry. -/
theorem segmentEval_at_entry (hD : descents μ T ⊆ D) (j : Fin n) :
    segmentEval μ (wordValue (tau n) (segmentWord μ D T) (T j)) = readingValues μ j := by
  rw [wordValue, segmentWord_apply, segmentEval_nextValue, segmentWord_multiplicity hD,
    segmentDepth_label]
  rfl

/-- Every coordinate agrees, also for the extra cuts used for earlier fillings. -/
theorem segmentEval_wordValue (hD : descents μ T ⊆ D) (a : Fin n) :
    segmentEval μ (wordValue (tau n) (segmentWord μ D T) a) = coordinates μ T a := by
  change _ = readingValues μ (T.symm a)
  simpa only [Equiv.apply_symm_apply] using segmentEval_at_entry hD (T.symm a)

/-- Equation (A.7) for the precise word v(T) of the paper. -/
theorem fillingWord_specialization (μ : Nat.Partition n) (T : StandardWord n) (a : Fin n) :
    segmentEval μ (wordValue (tau n) (fillingWord μ T) a) = coordinates μ T a :=
  segmentEval_wordValue (Finset.Subset.refl _) a

end LeanSF.QtKostka
