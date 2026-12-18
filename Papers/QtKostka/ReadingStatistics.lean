module

public import Papers.QtKostka.ReadingLabels
public import Papers.QtKostka.IncidenceTable
import Mathlib.Tactic.FinCases

/-!
# Reading statistics from finite diagrams

Write the arm, leg, cutoff and both descent tests with explicit
reading positions. All later example counts specialize these identities.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ}

/-- A concrete description of the two downward edges, the arms, legs and cutoffs. -/
def TwoEdges (μ : Nat.Partition n) (a b : Fin n) (f : Fin n → Fin n)
    (c r l : Fin n → ℕ) : Prop :=
  descentDomain μ = {a,b} ∧ lower μ = f ∧ cutoff μ = c ∧ arm μ = r ∧ leg μ = l

/-- The square has two arms of length one and two cells below the top. -/
theorem squareEdges : TwoEdges squareShape 0 1 ![2,3,2,3]
    ![2,3,4,4] ![1,0,1,0] ![0,0,1,1] := by
  refine ⟨squareShape_domain, funext squareShape_lower, ?_, ?_, ?_⟩
  · funext i
    rw [cutoff, squareShape_domain, squareShape_lower]
    fin_cases i <;> decide
  · funext i
    rw [arm, Finset.card_filter]
    simp only [RightOf, (squareShape_cells _).1, (squareShape_cells _).2]
    fin_cases i <;> decide
  · funext i
    rw [leg, Finset.card_filter]
    simp only [(squareShape_cells _).1, (squareShape_cells _).2]
    fin_cases i <;> decide

/-- The two top-row tails have lengths three and two in the five-cell diagram. -/
theorem edges32 : TwoEdges shape32 0 1 ![2,3,2,3,4]
    ![2,3,5,5,5] ![1,0,2,1,0] ![0,0,1,1,0] := by
  refine ⟨shape32_domain, funext shape32_lower, ?_, ?_, ?_⟩
  · funext i
    rw [cutoff, shape32_domain, shape32_lower]
    fin_cases i <;> decide
  · funext i
    rw [arm, Finset.card_filter]
    simp only [RightOf, (cells32 _).1, (cells32 _).2]
    fin_cases i <;> decide
  · funext i
    rw [leg, Finset.card_filter]
    simp only [(cells32 _).1, (cells32 _).2]
    fin_cases i <;> decide

/-- Aggregate the actual five statistics without changing any of the definitions. -/
noncomputable def wordStatistics (μ : Nat.Partition n) (w : Fin n → Fin k) :
    Finset (Fin n) × ℕ × ℕ × ℕ × ℕ :=
  (descents μ w, inversionCount μ w, fillingDegree μ w, inversion μ w, majorIndex μ w)

/-- Formula evaluated only with finite vectors, with the arm correction taken after counting. -/
def edgeStatistics (a b : Fin n) (f : Fin n → Fin n) (c r l : Fin n → ℕ)
    (w : Fin n → Fin k) : Finset (Fin n) × ℕ × ℕ × ℕ × ℕ :=
  let D := ({a,b} : Finset (Fin n)).filter fun i => w (f i) < w i
  let I := ∑ i : Fin n, (Finset.univ.filter fun j : Fin n =>
    i < j ∧ j.val < c i ∧ w j < w i).card
  (D, I, I + ∑ i ∈ D, (n - c i), I - ∑ i ∈ D, r i, ∑ i ∈ D, (l i + 1))

/-- The computation is valid on every word of either shape. -/
theorem TwoEdges.statistics {a b : Fin n} {f : Fin n → Fin n} {c r l : Fin n → ℕ}
    (h : TwoEdges μ a b f c r l) (w : Fin n → Fin k) :
    wordStatistics μ w = edgeStatistics a b f c r l w := by
  obtain ⟨hd,hf,hc,hr,hl⟩ := h
  simp only [wordStatistics, inversion, majorIndex, fillingDegree, inversionCount_eq_sum,
    descents, hd, hf, hc, hr, hl, edgeStatistics]

end LeanSF.QtKostka
