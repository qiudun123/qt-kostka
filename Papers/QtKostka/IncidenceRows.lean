module

public import Papers.QtKostka.PlacementColors

/-!
# Rows of the incidence table

The last two types can be ordered arbitrarily within one descent class.
We order L before U and use position tuples and then colors to break
ties. This fixes a linear order for the entire table.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ} {lam : Nat.Partition n}

/-- Words on the output lines of the table. -/
abbrev OutputWord (lam : Nat.Partition n) := ContentWords n (partitionRow lam)

/-- Words on the U lines of the table. -/
abbrev UpperWord (lam : Nat.Partition n) := ContentWords n (partitionRow lam.conjugate)

/-- A type and a filling, before specifying a row color. -/
abbrev TableLine (lam : Nat.Partition n) :=
  OutputWord lam ⊕ (StandardWord n ⊕ UpperWord lam)

/-- A row in Definition 2.1. -/
abbrev TableRow (lam : Nat.Partition n) := TableLine lam × Color n

/-- The associated set for each line, with strict descents only on O lines. -/
noncomputable def lineSet (μ : Nat.Partition n) : TableLine lam → Finset (Fin n)
  | .inl w => descents μ w.val
  | .inr (.inl T) => weakDescents μ T
  | .inr (.inr y) => weakDescents μ y.val

/-- Type and position tuple, with O preceding L and U in a tie. -/
noncomputable def lineKey : TableLine lam → ℕ ×ₗ Lex (Fin n → Fin n)
  | .inl w => toLex (0, positionKey (standardize w.val))
  | .inr (.inl T) => toLex (1, positionKey T)
  | .inr (.inr y) => toLex (2, positionKey (standardize y.val))

/-- The tuple in Definition 2.3 lists positions in decreasing letter order and
in decreasing position order among ties. -/
theorem positionKey_word_order (w : Fin n → Fin k) (i j : Fin n) :
    let p := ofLex (positionKey (standardize w))
    i < j ↔ w (p j) < w (p i) ∨ w (p j) = w (p i) ∧ p j < p i := by
  dsimp only [positionKey, ofLex_toLex]
  rw [← standardize_lt, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Fin.rev_lt_rev]

/-- The tuple is a permutation of all positions. -/
theorem positionKey_word_bijective (w : Fin n → Fin k) :
    Function.Bijective (ofLex (positionKey (standardize w))) :=
  (standardize w).symm.bijective.comp Fin.revPerm.bijective

/-- A tuple determines the word for known content. -/
theorem positionKey_word_injective (n : ℕ) (α : Fin k → ℕ) :
    Function.Injective (fun w : ContentWords n α => positionKey (standardize w.val)) :=
  (positionKey_injective n).comp (standardize_injective n α)

/-- No different lines receive the same key. -/
theorem lineKey_injective (lam : Nat.Partition n) :
    Function.Injective (lineKey (lam := lam)) := by
  rintro (u | (T | y)) (v | (S | z)) h <;>
    simp only [lineKey, toLex.injective.eq_iff, Prod.mk.injEq] at h
  · exact congrArg Sum.inl (positionKey_word_injective n _ h.2)
  · exact (by decide : (0 : ℕ) ≠ 1) h.1 |>.elim
  · exact (by decide : (0 : ℕ) ≠ 2) h.1 |>.elim
  · exact (by decide : (1 : ℕ) ≠ 0) h.1 |>.elim
  · exact congrArg (fun x => Sum.inr (Sum.inl x)) (positionKey_injective n h.2)
  · exact (by decide : (1 : ℕ) ≠ 2) h.1 |>.elim
  · exact (by decide : (2 : ℕ) ≠ 0) h.1 |>.elim
  · exact (by decide : (2 : ℕ) ≠ 1) h.1 |>.elim
  · exact congrArg (fun x => Sum.inr (Sum.inr x)) (positionKey_word_injective n _ h.2)

/-- Decreasing associated set, then type and tuple, then increasing color. -/
noncomputable def tableRowKey (μ : Nat.Partition n) (r : TableRow lam) :
    (Lex (Fin n → ℕ))ᵒᵈ ×ₗ ((ℕ ×ₗ Lex (Fin n → Fin n)) ×ₗ Color n) :=
  toLex (OrderDual.toDual (descentKey (lineSet μ r.1)), toLex (lineKey r.1, r.2))

/-- The full key separates the rows. -/
theorem tableRowKey_injective (lam μ : Nat.Partition n) :
    Function.Injective (tableRowKey (lam := lam) μ) := by
  intro r s h
  have he := toLex.injective (congrArg Prod.snd (toLex.injective h))
  have hs := congrArg Prod.snd he
  exact Prod.ext (lineKey_injective lam (congrArg Prod.fst he)) hs

/-- The total row order, for use as a local instance only. -/
noncomputable abbrev tableRowOrder (lam μ : Nat.Partition n) : LinearOrder (TableRow lam) :=
  LinearOrder.lift' (tableRowKey μ) (tableRowKey_injective lam μ)

/-- Strict precedence in Definition 2.3. -/
def RowBefore (μ : Nat.Partition n) (r s : TableRow lam) : Prop :=
  tableRowKey μ r < tableRowKey μ s

/-- All rows preceding the first color of an output line are determined by their lines. -/
theorem rowBefore_zero (μ : Nat.Partition n) (r s : TableLine lam) (c : Color n) :
    RowBefore μ (r,c) (s,zeroColor n) ↔
      descentKey (lineSet μ s) < descentKey (lineSet μ r) ∨
        lineSet μ r = lineSet μ s ∧ lineKey r < lineKey s := by
  have hc : ¬ c < zeroColor n := Nat.not_lt_zero _
  simp only [RowBefore, tableRowKey, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual,
    OrderDual.toDual_inj, (descentKey_injective n).eq_iff, hc, and_false, or_false]

/-- Exact criterion for an earlier output row. -/
theorem rowBefore_output (μ : Nat.Partition n) (v w : OutputWord lam) (c : Color n) :
    RowBefore (lam := lam) μ (.inl v,c) (.inl w,zeroColor n) ↔
      descentKey (descents μ w.val) < descentKey (descents μ v.val) ∨
        descents μ v.val = descents μ w.val ∧
          positionKey (standardize v.val) < positionKey (standardize w.val) := by
  simp only [rowBefore_zero, lineSet, lineKey, Prod.Lex.toLex_lt_toLex,
    lt_self_iff_false, true_and, false_or]

/-- An L or U row precedes the target precisely for a larger associated set. -/
theorem rowBefore_flag (μ : Nat.Partition n) (v : StandardWord n ⊕ UpperWord lam)
    (w : OutputWord lam) (c : Color n) :
    RowBefore (lam := lam) μ (.inr v,c) (.inl w,zeroColor n) ↔
      descentKey (descents μ w.val) < descentKey (lineSet (lam := lam) μ (.inr v)) := by
  cases v <;> simp [rowBefore_zero, lineSet, lineKey, Prod.Lex.toLex_lt_toLex]

end LeanSF.QtKostka
