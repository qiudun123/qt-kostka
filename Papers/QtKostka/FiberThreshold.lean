module

public import Papers.QtKostka.FirstEvaluation

/-!
# Integer thresholds and reversal of variables

Treat the least integer cutoff and the complement comparison
pointwise. Reversal is an involution already on the bounded
polynomials, before passage to functions.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {D : Finset (Fin n)}

/-- The least integer cutoff of the opening statement of Section 3. -/
theorem first_threshold (T : DescentFiber μ D) :
    IsLeast {d : ℤ | T ∈ firstOnFiber μ d D} (fillingDegree μ T.val : ℤ) := by
  have he (d : ℤ) : T ∈ firstOnFiber μ d D ↔ (fillingDegree μ T.val : ℤ) ≤ d := by
    rw [firstOnFiber_eq,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  exact ⟨(he _).mpr le_rfl,fun d h => (he d).mp h⟩

/-- Reversal twice acts by the identity on all polynomials in the label variables. -/
theorem reverse_variables_twice {R : Type*} [CommRing R] (p : MvPolynomial (Fin n) R) :
    rename Fin.rev (rename Fin.rev p) = p := by
  rw [rename_rename,show (Fin.rev ∘ Fin.rev : Fin n → Fin n) = id from funext Fin.rev_rev,
    rename_id]
  rfl

/-- The degree is exactly preserved, in particular on every bounded subspace. -/
theorem reverse_variables_degree {R : Type*} [CommRing R] (p : MvPolynomial (Fin n) R) :
    (rename Fin.rev p).totalDegree = p.totalDegree := by
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  simpa only [reverse_variables_twice] using totalDegree_rename_le Fin.rev (rename Fin.rev p)

/-- Compare the high-degree tail and the complementary low-degree segment with no truncation. -/
theorem complement_threshold (μ : Nat.Partition n) (T : StandardWord n) (d : ℤ) :
    (fillingDegree μ (complementWord T) : ℤ) ≤ (n.choose 2 : ℤ) - d - 1 ↔
      d < fillingDegree μ T := by
  rw [fillingDegree_complement,Int.ofNat_sub (fillingDegree_le μ T)]
  omega

/-- Complementation identifies the two sets counted in the proof of Corollary 3.9. -/
theorem complement_threshold_equiv (hD : D ⊆ descentDomain μ) (d : ℤ) :
    (Finset.univ.filter fun T : DescentFiber μ D => d < (fillingDegree μ T.val : ℤ)).card =
      (Finset.univ.filter fun T : DescentFiber μ (complementDescents μ D) =>
        (fillingDegree μ T.val : ℤ) ≤ (n.choose 2 : ℤ) - d - 1).card := by
  apply Finset.card_equiv (complementFiber hD)
  intro T
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact (complement_threshold μ T.val d).symm

end LeanSF.QtKostka
