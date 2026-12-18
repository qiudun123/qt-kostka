module

public import Papers.QtKostka.PaddedStatistics

/-!
# The two lists at fixed statistics

The paired objects carry the original semistandard and standard tableaux
as data. The fixed-statistic subtypes count precisely the two lists that
are matched in the proof of Theorem 6.3.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ} {d : ℕ} {D : Finset (Fin n)}

/-- The source of the tableau matching in (12). -/
abbrev TableauPairs (n : ℕ) (α : Fin k → ℕ) :=
  Σ ρ : Nat.Partition n, SSYT ρ α × SYT ρ

/-- Statistics attached to the second tableau. -/
noncomputable def pairStat (μ : Nat.Partition n) (p : TableauPairs n α) :
    ℕ × Finset (Fin n) := (cocharge p.2.2, tableauD μ p.2.2)

/-- Statistics of the target filling. -/
noncomputable def wordStat (μ : Nat.Partition n) (w : ContentWords n α) :
    ℕ × Finset (Fin n) := (fillingDegree μ w.val, descents μ w.val)

/-- The list of pairs before the preferred pairs are removed. -/
abbrev PairLevel (μ : Nat.Partition n) (α : Fin k → ℕ) (d : ℕ) (D : Finset (Fin n)) :=
  {p : TableauPairs n α // pairStat μ p = (d,D)}

/-- All words of the chosen content, degree and descent set. -/
abbrev WordLevel (μ : Nat.Partition n) (α : Fin k → ℕ) (d : ℕ) (D : Finset (Fin n)) :=
  {w : ContentWords n α // wordStat μ w = (d,D)}

/-- Separate the two conditions on the standard tableau. -/
def splitPairs (μ : Nat.Partition n) (α : Fin k → ℕ) (d : ℕ) (D : Finset (Fin n)) :
    PairLevel μ α d D ≃ Σ ρ : Nat.Partition n, SSYT ρ α × AssignedTableaux ρ μ d D where
  toFun p := ⟨p.val.1,p.val.2.1,⟨⟨p.val.2.2,(Prod.mk.inj p.property).1⟩,
    (Prod.mk.inj p.property).2⟩⟩
  invFun p := ⟨⟨p.1,p.2.1,p.2.2.val.val⟩,Prod.ext p.2.2.val.property p.2.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- View a word in the descent fiber and then impose the degree condition. -/
def splitWords (μ : Nat.Partition n) (α : Fin k → ℕ) (d : ℕ) (D : Finset (Fin n)) :
    WordLevel μ α d D ≃ ↥(exactContent μ d D α) where
  toFun w := ⟨⟨w.val,(Prod.mk.inj w.property).2⟩,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Prod.mk.inj w.property).1⟩⟩
  invFun w := ⟨w.val.val,Prod.ext (Finset.mem_filter.mp w.property).2 w.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Total sizes of both lists agree for each weak composition, degree and descent set. -/
theorem matchLevel_card (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (d : ℕ) (D : Finset (Fin n)) :
    Fintype.card (PairLevel μ α d D) = Fintype.card (WordLevel μ α d D) := by
  rw [Fintype.card_congr (splitPairs μ α d D), Fintype.card_congr (splitWords μ α d D),
    Fintype.card_coe, exactContent_card_sum μ D d hα, Fintype.card_sigma]
  simp only [Fintype.card_prod, assignedTableaux_card, kostkaCount]

end LeanSF.QtKostka
