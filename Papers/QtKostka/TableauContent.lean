module

public import Papers.QtKostka.TableauGeometry

/-!
# Diagonal contents of a tableau

The diagonal content of a cell is column minus row. We shift every
content by n so all exponents are nonnegative. The shift cancels in
the coefficients of the seminormal action.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {T : StandardWord n} {a b : Fin n}

/-- The row coordinate is bounded by the degree of the partition. -/
theorem rowAt_lt_degree (lam : Nat.Partition n) (a : Fin n) : rowAt lam a < n :=
  (cellRow (reading lam a)).isLt.trans_le (partitionLength_le_degree lam)

/-- Diagonal content shifted by n, in reading positions. -/
noncomputable def contentIndex (lam : Nat.Partition n) (a : Fin n) : ℕ :=
  n + colAt lam a - rowAt lam a

/-- The subtraction in the shifted content is exact. -/
theorem contentIndex_add (lam : Nat.Partition n) (a : Fin n) :
    contentIndex lam a + rowAt lam a = n + colAt lam a :=
  Nat.sub_add_cancel ((rowAt_lt_degree lam a).le.trans (Nat.le_add_right _ _))

/-- Shifted contents, including their successors, remain in one period. -/
theorem contentIndex_succ_lt (lam : Nat.Partition n) (a : Fin n) :
    contentIndex lam a + 1 < colorModulus n := by
  have hc := (col_lt_width (reading lam a)).trans_le (width_le lam)
  change colAt lam a < n at hc
  have he := contentIndex_add lam a
  have ht := twice_lt_colorModulus n
  omega

/-- Each content lies in the indicated period. -/
theorem contentIndex_lt (lam : Nat.Partition n) (a : Fin n) :
    contentIndex lam a < colorModulus n := (Nat.lt_succ_self _).trans (contentIndex_succ_lt lam a)

/-- The eigenvalue at a given position. -/
noncomputable def contentPower (lam : Nat.Partition n) (a : Fin n) : ColorField n :=
  tau n ^ contentIndex lam a

/-- The diagonal value carried by label j of a permutation. -/
noncomputable def tableauValue (lam : Nat.Partition n) (T : StandardWord n) (j : Fin n) :
    ColorField n := wordCoordinates (contentPower lam) T j

/-- Explicit evaluation as a power. -/
theorem tableauValue_apply (lam : Nat.Partition n) (T : StandardWord n) (j : Fin n) :
    tableauValue lam T j = tau n ^ contentIndex lam (T.symm j) := rfl

/-- The order of the field generator separates all different diagonals. -/
theorem contentPower_eq {μ : Nat.Partition n} :
    contentPower lam a = contentPower μ b ↔ contentIndex lam a = contentIndex μ b :=
  ⟨(tau_isPrimitiveRoot n).pow_inj (contentIndex_lt lam a) (contentIndex_lt μ b),
    congrArg (fun d => tau n ^ d)⟩

/-- A ratio of t means that the exponents differ by exactly one. -/
theorem contentPower_succ :
    contentPower lam b = tau n * contentPower lam a ↔
      contentIndex lam b = contentIndex lam a + 1 := by
  rw [contentPower, contentPower, ← pow_succ']
  exact ⟨(tau_isPrimitiveRoot n).pow_inj (contentIndex_lt _ _) (contentIndex_succ_lt _ _),
    congrArg (fun d => tau n ^ d)⟩

/-- Exchanging two consecutive letters exchanges the corresponding values. -/
theorem tableauValue_adjacent (lam : Nat.Partition n) (T : StandardWord n) (i : Fin (n-1))
    (j : Fin n) :
    tableauValue lam (adjacentWord i T) j = tableauValue lam T (positionSwap i j) :=
  wordCoordinates_switch _ _ _ _ _

end LeanSF.QtKostka
