module

public import Papers.QtKostka.IncidenceRows
public import Papers.QtKostka.IncidenceColumns

/-!
# The actual incidence matrix and odd fillings

The defining test uses counts of placements and a set of columns with
the specified individual costs. Neither the field-valued evaluations nor
the subspaces and their dimensions enter this definition.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- All placements for each line and column, recorded by color before the second hit. -/
noncomputable def tableResidues (μ : Nat.Partition n) :
    TableLine lam → TableColumn lam → List (Color n)
  | .inl w, C => (columnTerms C).flatMap (outputResidues μ w)
  | .inr (.inl T), (.inl e, z) =>
      placementResidues μ (standardOnesEquiv n T) (artinPowers e.val) z
  | .inr (.inl _), (.inr _, _) => []
  | .inr (.inr _), (.inl _, _) => []
  | .inr (.inr y), (.inr e, z) => placementResidues μ y (artinPowers e.val) z

/-- The nonnegative integer matrix in Section 2, including both cyclic color hits. -/
noncomputable def incidence (lam μ : Nat.Partition n) :
    Matrix (TableRow lam) (TableColumn lam) ℕ :=
  Matrix.of fun r C => incidenceCount (tableResidues μ r.1 C) r.2

/-- The actual cardinality formula counts by positions of the list. -/
theorem incidence_apply (μ : Nat.Partition n) (r : TableLine lam) (c : Color n)
    (C : TableColumn lam) :
    incidence lam μ (r,c) C =
      ∑ j : Fin (tableResidues μ r C).length, if c = (tableResidues μ r C).get j ∨
        c = shiftedColor ((tableResidues μ r C).get j) then 1 else 0 := rfl

/-- The reduction modulo two of one selected row sum. -/
noncomputable def rowBit (μ : Nat.Partition n) (S : Finset (TableColumn lam))
    (r : TableRow lam) : ZMod 2 :=
  ((∑ C ∈ S, incidence lam μ r C : ℕ) : ZMod 2)

/-- The selected columns give the parity required up to the target row. -/
def HasOddPattern (μ : Nat.Partition n) (w : OutputWord lam)
    (S : Finset (TableColumn lam)) : Prop :=
  (∀ r : TableRow lam, RowBefore μ r (.inl w,zeroColor n) → rowBit μ S r = 0) ∧
    rowBit μ S (.inl w,zeroColor n) = 1

/-- Definition 2.9 in the original order with the complementary degree budget. -/
def OddFilling (μ : Nat.Partition n) (w : OutputWord lam) : Prop :=
  ∃ S : Finset (TableColumn lam),
    (∀ C ∈ S, columnCost C ≤ n.choose 2 - fillingDegree μ w.val) ∧ HasOddPattern μ w S

/-- No truncation occurs in the budget and the allowed sets are exactly those in Section 5. -/
theorem oddFilling_iff {μ : Nat.Partition n} {w : OutputWord lam} {s : ℤ}
    (hs : s = (n.choose 2 : ℤ) - fillingDegree μ w.val) :
    OddFilling μ w ↔ ∃ S ⊆ lowColumns lam s, HasOddPattern μ w S := by
  have he (C : TableColumn lam) :
      columnCost C ≤ n.choose 2 - fillingDegree μ w.val ↔ C ∈ lowColumns lam s := by
    rw [mem_lowColumns, hs, ← Int.ofNat_sub (fillingDegree_le μ w.val)]
    exact Int.ofNat_le.symm
  simp only [OddFilling, he, Finset.subset_iff]

/-- The field value from the placement lists in Definition 5.8. -/
noncomputable def lineValue (μ : Nat.Partition n) (S : Finset (TableColumn lam))
    (r : TableLine lam) : ColorField n :=
  colorValue S (tableResidues μ r)

/-- Add the contributions of the columns without identifying equal residues. -/
theorem lineValue_sum (μ : Nat.Partition n) (S : Finset (TableColumn lam)) (r : TableLine lam) :
    lineValue μ S r = ∑ C ∈ S, residueValue (tableResidues μ r C) :=
  colorValue_eq_sum _ _

/-- Condition (82) on the flag rows with larger associated sets. -/
def HigherFlags (μ : Nat.Partition n) (D : Finset (Fin n)) (S : Finset (TableColumn lam)) : Prop :=
  ∀ v : StandardWord n ⊕ UpperWord lam,
    descentKey D < descentKey (lineSet (lam := lam) μ (.inr v)) → lineValue μ S (.inr v) = 0

end LeanSF.QtKostka
