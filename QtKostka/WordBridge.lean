module

public import QtKostka.ChallengeDefs
public import Papers.QtKostka.Main

public section

/-! From the independent recursive sorting and color rules to the tested incidence matrix. -/

namespace QtKostka.Bridge
open Challenge
open scoped Classical
variable {n k : ℕ} {lam : Nat.Partition n}

/-- Each prefix of the recorded list agrees, including early termination. -/
theorem steps_eq (m : ℕ) (w : Fin n → Fin k) :
    leftmostStepsAux m w = LeanSF.QtKostka.leftmostStepsAux m w := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    rw [leftmostStepsAux, LeanSF.QtKostka.leftmostStepsAux]
    simp only [ih]
    rfl

/-- Reverse application of the exchanges, retaining all copies and colors. -/
theorem pass_eq (l : List (Fin (n-1))) (ps : List (ColoredTerm n)) :
    exchangePass l ps = LeanSF.QtKostka.exchangePass l ps := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [exchangePass, ih]
    rfl

/-- The two column types give the same lists as in the incidence proof. -/
theorem columns_eq (C : TableColumn lam) :
    columnTerms C = LeanSF.QtKostka.columnTerms (lam := lam) C := by
  obtain ⟨e | e,z⟩ := C
  · rfl
  · rw [columnTerms, upperTerms, pass_eq, sortingSteps, leftmostSteps, steps_eq]
    rfl

/-- Compare output, lower and upper rows for both types of column. -/
theorem residues_eq (μ : Nat.Partition n) (r : TableLine lam) (C : TableColumn lam) :
    tableResidues μ r C = LeanSF.QtKostka.tableResidues (lam := lam) μ r C := by
  rcases r with w | T | y
  · rw [tableResidues, columns_eq]
    rfl
  · obtain ⟨e | e,z⟩ := C <;> rfl
  · obtain ⟨e | e,z⟩ := C <;> rfl

/-- Every entry of the incidence matrix agrees over the natural numbers. -/
theorem matrix_eq (lam μ : Nat.Partition n) :
    incidence lam μ = LeanSF.QtKostka.incidence lam μ := by
  apply Matrix.ext
  intro r C
  change incidenceCount (tableResidues μ r.1 C) r.2 = _
  rw [residues_eq]
  rfl

/-- The initial segment of parity equations is unchanged. -/
theorem pattern_iff (μ : Nat.Partition n) (w : OutputWord lam) (S : Finset (TableColumn lam)) :
    HasOddPattern μ w S ↔ LeanSF.QtKostka.HasOddPattern (lam := lam) μ w S := by
  simp only [HasOddPattern, rowBit, matrix_eq]
  rfl

/-- Equivalence of the original test, including the cost restriction. -/
theorem odd_iff (μ : Nat.Partition n) (w : OutputWord lam) :
    OddFilling μ w ↔ LeanSF.QtKostka.OddFilling (lam := lam) μ w := by
  simp only [OddFilling, pattern_iff]
  rfl

/-- Equality of the actual sets, before taking weights or cardinalities. -/
theorem words_eq (lam μ : Nat.Partition n) :
    oddWords lam μ = LeanSF.QtKostka.oddWords lam μ := by
  have aux : OddFilling (lam := lam) μ = LeanSF.QtKostka.OddFilling (lam := lam) μ := by
    funext w
    exact propext (odd_iff μ w)
  unfold oddWords
  simp only [aux]
  rfl

/-- Equality on each joint fiber. -/
theorem exact_eq (lam μ : Nat.Partition n) (d : ℕ) (D : Finset (Fin n)) :
    exactOdd lam μ d D = LeanSF.QtKostka.exactOdd lam μ d D := by
  unfold exactOdd LeanSF.QtKostka.exactOdd
  exact Finset.filter_congr fun w _ => odd_iff (lam := lam) μ w.val

/-- The well-founded recurrences for deletion use the same predecessors and multiplicities. -/
theorem sorted_eq (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    orderedDescents μ d lam = LeanSF.QtKostka.orderedDescents μ d lam := by
  with_unfolding_all rfl

/-- The actual finite index has the rank defined without knowing either length equality. -/
theorem rank_eq (μ : Nat.Partition n) {d : ℕ} (x : TableauLevel lam d) :
    rankAt x = (LeanSF.QtKostka.tableauIndex μ d lam x).val := rfl

/-- The alternate implementation by optional lookup always retrieves the actual entry. -/
theorem assigned_eq (μ : Nat.Partition n) (x : SYT lam) :
    assigned μ x = LeanSF.QtKostka.tableauD (lam := lam) μ x := by
  rw [assigned, sorted_eq, rank_eq μ, List.getElem?_eq_getElem (Fin.isLt _)]
  rfl

end QtKostka.Bridge
