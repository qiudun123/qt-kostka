module

public import Papers.QtKostka.OutputSpace

/-!
# The new last positions in the intermediate space

The two surrounding tails differ at just one degree. In addition, a
witness for a last position can be scaled to one at that word. Its
vanishing conditions use the increasing position lists of the output rows.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace Module
open scoped Classical

variable {n k l : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)}
  {α : Fin k → ℕ} {β : Fin l → ℕ} {s : ℤ} {r : List (Fin (n-1))}

/-- Last positions in E, in the same order as in L. -/
noncomputable def outputLast (μ : Nat.Partition n) (D : Finset (Fin n))
    (α : Fin k → ℕ) (β : Fin l → ℕ) (r : List (Fin (n-1))) (s : ℤ) :
    Finset (ContentFiber μ α D) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (ContentFiber μ α D) := contentFiberOrder μ α D
  exact lastPositions (outputSpace μ D α β r s)

/-- Last positions are specified by vanishing on smaller position tuples. -/
theorem mem_outputLast {w : ContentFiber μ α D} :
    w ∈ outputLast μ D α β r s ↔
      ∃ f ∈ outputSpace μ D α β r s, f w ≠ 0 ∧
        ∀ v : ContentFiber μ α D, positionKey (standardize v.val.val) <
          positionKey (standardize w.val.val) → f v = 0 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (ContentFiber μ α D) := contentFiberOrder μ α D
  have he (v : ContentFiber μ α D) :
      fillingKey μ (standardize w.val.val) < fillingKey μ (standardize v.val.val) ↔
      positionKey (standardize v.val.val) < positionKey (standardize w.val.val) := by
    rw [fillingKey_lt_iff, descents_standardize, descents_standardize, v.property, w.property]
    exact ⟨fun h => (h.resolve_left (lt_irrefl (descentKey D))).2, fun h => .inr ⟨rfl, h⟩⟩
  unfold outputLast
  rw [mem_lastPositions]
  constructor
  · rintro ⟨f, hf, hw, hz⟩
    exact ⟨f, hf, hw, fun v hv => hz v ((he v).mpr hv)⟩
  · rintro ⟨f, hf, hw, hz⟩
    exact ⟨f, hf, hw, fun v hv => hz v ((he v).mp hv)⟩

/-- We can normalize a nonzero pivot to one at the selected row. -/
theorem outputLast_normalized {w : ContentFiber μ α D} (h : w ∈ outputLast μ D α β r s) :
    ∃ f ∈ outputSpace μ D α β r s, f w = 1 ∧
      ∀ v : ContentFiber μ α D, positionKey (standardize v.val.val) <
        positionKey (standardize w.val.val) → f v = 0 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  obtain ⟨f, hf, hw, hz⟩ := mem_outputLast.mp h
  refine ⟨(f w)⁻¹ • f, Submodule.smul_mem _ _ hf, ?_, fun v hv => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hw]
  · rw [Pi.smul_apply, hz v hv, smul_zero]

/-- Monotonicity of last positions for the two inclusions in Theorem 5.7. -/
theorem lastPosition_bounds (μ : Nat.Partition n) (D : Finset (Fin n))
    (α : Fin k → ℕ) (β : Fin l → ℕ) (r : List (Fin (n-1))) (s : ℤ) :
    lowerLast μ D α s ⊆ outputLast μ D α β r s ∧
      outputLast μ D α β r s ⊆ lowerLast μ D α (s+1) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (ContentFiber μ α D) := contentFiberOrder μ α D
  exact ⟨lastPositions_mono (lowerSpace_le_output μ D α β r s),
    lastPositions_mono (output_le_lowerSpace μ D α β r s)⟩

/-- The difference is precisely the part at the complementary degree, including d = 0. -/
theorem outputLast_sdiff (μ : Nat.Partition n) (D : Finset (Fin n))
    (hα : IsWeakComposition n α) (β : Fin l → ℕ) (r : List (Fin (n-1))) (s : ℤ) :
    outputLast μ D α β r s \ lowerLast μ D α s =
      (outputLast μ D α β r s).filter (fun w =>
        (fillingDegree μ w.val.val : ℤ) = (n.choose 2 : ℤ) - s) := by
  ext w
  rw [Finset.mem_sdiff, mem_lowerLast hα, Finset.mem_filter]
  refine and_congr_right fun hw => ?_
  have h := (mem_lowerLast hα w).mp ((lastPosition_bounds μ D α β r s).2 hw)
  omega

/-- Counting the new pivots gives the actual dimension difference. -/
theorem card_outputLast_sdiff (μ : Nat.Partition n) (D : Finset (Fin n))
    (α : Fin k → ℕ) (β : Fin l → ℕ) (r : List (Fin (n-1))) (s : ℤ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    (outputLast μ D α β r s \ lowerLast μ D α s).card =
      finrank (ColorField n) (outputSpace μ D α β r s) - finrank (ColorField n) (lowerSpace μ D α s) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (ContentFiber μ α D) := contentFiberOrder μ α D
  rw [Finset.card_sdiff_of_subset (lastPosition_bounds μ D α β r s).1]
  exact congrArg₂ Nat.sub (card_lastPositions _) (card_lastPositions _)

end LeanSF.QtKostka
