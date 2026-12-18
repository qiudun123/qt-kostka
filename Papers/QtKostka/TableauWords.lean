module

public import Papers.QtKostka.WordUniqueness

/-!
# Young tableaux in the prescribed reading order

Rows are counted upwards. The entries of a filling are indexed by the
same reading positions as in the definition of the filling statistics.
All pairs of boxes in a row or column enter the inequalities.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- Strict increase left to right within each row of a standard filling. -/
def TableauRows (lam : Nat.Partition n) (T : StandardWord n) : Prop :=
  ∀ ⦃i j⦄, rowAt lam i = rowAt lam j → colAt lam i < colAt lam j → T i < T j

/-- Strict increase upwards in each column. -/
def TableauColumns (lam : Nat.Partition n) (w : Fin n → Fin k) : Prop :=
  ∀ ⦃i j⦄, rowAt lam i < rowAt lam j → colAt lam i = colAt lam j → w i < w j

/-- A standard Young tableau viewed as a permutation in reading order. -/
def TableauStandard (lam : Nat.Partition n) (T : StandardWord n) : Prop :=
  TableauRows lam T ∧ TableauColumns lam T

/-- A semistandard filling has weak rows and strict columns. -/
def SemistandardWord (lam : Nat.Partition n) (w : Fin n → Fin k) : Prop :=
  (∀ ⦃i j⦄, rowAt lam i = rowAt lam j → colAt lam i < colAt lam j → w i ≤ w j) ∧
    TableauColumns lam w

/-- The finite indexing set of tableaux of a fixed shape and prescribed content. -/
abbrev SSYT (lam : Nat.Partition n) (α : Fin k → ℕ) :=
  {w : ContentWords n α // SemistandardWord lam w.val}

/-- Standard tableaux of a fixed partition, with each label used exactly once. -/
abbrev SYT (lam : Nat.Partition n) := {T : StandardWord n // TableauStandard lam T}

/-- The ordinary Kostka number as a count. -/
noncomputable def kostkaCount (lam : Nat.Partition n) (α : Fin k → ℕ) : ℕ :=
  Fintype.card (SSYT lam α)

/-- On permutations the weak row inequalities are automatically strict. -/
theorem tableauStandard_iff (lam : Nat.Partition n) (T : StandardWord n) :
    TableauStandard lam T ↔ SemistandardWord lam T := by
  refine and_congr_left' ⟨fun h _ _ hr hc => (h hr hc).le, ?_⟩
  intro h i j hr hc
  exact (h hr hc).lt_of_ne (T.injective.ne ((index_lt_iff lam i j).mpr (.inr ⟨hr,hc⟩)).ne)

/-- The identification of SYT with semistandard tableaux of singleton content. -/
noncomputable def tableauOnes (lam : Nat.Partition n) :
    SYT lam ≃ SSYT lam (onesContent n) :=
  (standardOnesEquiv n).subtypeEquiv (fun T => tableauStandard_iff lam T)

/-- The cardinality at singleton content is the number of standard tableaux. -/
theorem kostkaCount_ones (lam : Nat.Partition n) :
    kostkaCount lam (onesContent n) = Fintype.card (SYT lam) :=
  (Fintype.card_congr (tableauOnes lam)).symm

/-- Standardizing, with ties broken by reading position, tests exactly semistandardness. -/
theorem standardize_tableau_iff (lam : Nat.Partition n) (w : Fin n → Fin k) :
    TableauStandard lam (standardize w) ↔ SemistandardWord lam w := by
  constructor
  · rintro ⟨hr,hc⟩
    constructor
    · intro i j he hl
      exact ((standardize_lt w i j).mp (hr he hl)).elim LT.lt.le (fun h => h.1.le)
    · intro i j hl he
      have hij := (index_lt_iff lam j i).mpr (.inl hl)
      exact ((standardize_lt w i j).mp (hc hl he)).resolve_right (fun h => hij.not_gt h.2)
  · rintro ⟨hr,hc⟩
    constructor
    · intro i j he hl
      exact (standardize_lt w i j).mpr ((hr he hl).eq_or_lt.elim
        (fun h => .inr ⟨h,(index_lt_iff lam i j).mpr (.inr ⟨he,hl⟩)⟩) Or.inl)
    · intro i j hl he
      exact (standardize_lt w i j).mpr (.inl (hc hl he))

end LeanSF.QtKostka
