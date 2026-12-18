module

public import Papers.QtKostka.IncidenceTable

/-!
# The choice of order on flag rows

Definition 2.3 allows any fixed tie order on L and U rows.
Give the flag rows arbitrary distinct keys in a linearly ordered type.
The resulting order has the same initial segments ending at output rows.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {B : Type*}

/-- Keys for the rows within one descent set. Output and flag rows are
separated by their tags, so flags cannot precede tied outputs. -/
noncomputable def withinSet (f : (StandardWord n ⊕ UpperWord lam) × Color n → B)
    (r : TableRow lam) : ℕ ×ₗ ((Lex (Fin n → Fin n) ×ₗ Color n) ⊕ₗ B) :=
  match r with
  | (.inl w,c) => toLex (0,toLex (.inl (toLex (positionKey (standardize w.val),c))))
  | (.inr v,c) => toLex (1,toLex (.inr (f (v,c))))

/-- Use the fixed decreasing binary order for distinct descent sets. -/
noncomputable def variableRowKey (μ : Nat.Partition n)
    (f : (StandardWord n ⊕ UpperWord lam) × Color n → B) (r : TableRow lam) :=
  toLex (OrderDual.toDual (descentKey (lineSet μ r.1)), withinSet f r)

/-- The key distinguishes all rows as long as it distinguishes flag rows. -/
theorem variableRowKey_injective (μ : Nat.Partition n)
    {f : (StandardWord n ⊕ UpperWord lam) × Color n → B} (hf : Function.Injective f) :
    Function.Injective (variableRowKey μ f) := by
  rintro ⟨w | v,c⟩ ⟨w' | v',c'⟩ h <;>
    have h' := congrArg Prod.snd (toLex.injective h) <;>
    simp only [withinSet, toLex.injective.eq_iff, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
      true_and, zero_ne_one, false_and, one_ne_zero] at h'
  · exact Prod.ext (congrArg Sum.inl (positionKey_word_injective n _ h'.1)) h'.2
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hf h')
    rfl

/-- The strict output comparisons include the color tie breaker. -/
theorem output_row_comparison (μ : Nat.Partition n) (w w' : OutputWord lam) (c c' : Color n) :
    RowBefore (lam := lam) μ (.inl w,c) (.inl w',c') ↔
      descentKey (descents μ w'.val) < descentKey (descents μ w.val) ∨
      descents μ w.val = descents μ w'.val ∧
        (positionKey (standardize w.val) < positionKey (standardize w'.val) ∨ w = w' ∧ c < c') := by
  have hp (x y : OutputWord lam) : positionKey (standardize x.val) =
      positionKey (standardize y.val) ↔ x = y := (positionKey_word_injective n _).eq_iff
  simp only [RowBefore, tableRowKey, lineSet, lineKey, Prod.Lex.toLex_lt_toLex,
    OrderDual.toDual_lt_toDual, OrderDual.toDual_inj, (descentKey_injective n).eq_iff,
    toLex.injective.eq_iff, Prod.mk.injEq, lt_self_iff_false, true_and, false_or, hp]

variable [LinearOrder B]

/-- The rows before the target are independent of all relative comparisons
of flags, even if distinct colors of a flag are interleaved with other flags. -/
theorem variableRowKey_before (μ : Nat.Partition n)
    (f : (StandardWord n ⊕ UpperWord lam) × Color n → B) (r : TableRow lam)
    (w : OutputWord lam) :
    variableRowKey μ f r < variableRowKey μ f (.inl w,zeroColor n) ↔
      RowBefore μ r (.inl w,zeroColor n) := by
  obtain ⟨v | v,c⟩ := r
  · have hc : ¬ c < zeroColor n := Nat.not_lt_zero _
    rw [rowBefore_output]
    simp [variableRowKey,withinSet,lineSet, Prod.Lex.toLex_lt_toLex,
      (descentKey_injective n).eq_iff, hc]
  · rw [rowBefore_flag]
    simp [variableRowKey,withinSet,lineSet, Prod.Lex.toLex_lt_toLex]

/-- Therefore every such order gives exactly the same odd fillings. -/
theorem oddFilling_flag_order (μ : Nat.Partition n)
    (f : (StandardWord n ⊕ UpperWord lam) × Color n → B) (w : OutputWord lam) :
    OddFilling μ w ↔ ∃ S : Finset (TableColumn lam),
      (∀ C ∈ S, columnCost C ≤ n.choose 2 - fillingDegree μ w.val) ∧
      (∀ r, variableRowKey μ f r < variableRowKey μ f (.inl w,zeroColor n) → rowBit μ S r = 0) ∧
        rowBit μ S (.inl w,zeroColor n) = 1 := by
  simp only [variableRowKey_before, OddFilling, HasOddPattern]

end LeanSF.QtKostka
