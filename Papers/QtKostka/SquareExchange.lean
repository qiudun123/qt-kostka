module

public import Papers.QtKostka.SquareColumns
import Mathlib.Tactic.FinCases

/-!
# The one exchange and the repeated-digit discard

The only selected upper exponent is constant on each block. Its
single rearrangement produces exactly three surviving terms.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- Block permutations cannot change 2200. -/
theorem rearranges2200 (e : Fin 4 → ℕ) :
    Rearranges (![2,2] : Fin 2 → ℕ) (squareDigits 2) e ↔ e = squareDigits 2 := by
  constructor
  · rintro ⟨T,hT,he⟩
    have h : ∀ i j : Fin 4, (j ∈ labelBlock 4 ![2,2] 0 ↔ i ∈ labelBlock 4 ![2,2] 0) →
        squareDigits 2 j = squareDigits 2 i := by decide
    exact funext fun i => (he i).trans (h i _ (hT 0 i).symm)
  · rintro rfl
    exact rearranges_refl _ _

/-- The unique initial term of the upper column. -/
theorem squareHigh_initial :
    initialTerms squareHigh (colorOf 4 2) = [(squareDigits 2,colorOf 4 2)] := by
  suffices (initialTerms squareHigh (colorOf 4 2)).Perm [(squareDigits 2,colorOf 4 2)] from
    List.perm_singleton.mp this
  apply (List.perm_ext_iff_of_nodup (initialTerms_nodup _ _) (by simp)).mpr
  rintro ⟨e,z⟩
  rw [mem_initialTerms (rows_total _),relabel_rearranges conj22_rows]
  change Rearranges (![2,2] : Fin 2 → ℕ) (squareDigits 2) e ∧ z = _ ↔ _
  simp [rearranges2200]

/-- The five terms before discarding. -/
theorem squareColumn_upper :
    (columnTerms (squareColumn 5)).Perm (listedExchange 1 (squareDigits 2,colorOf 4 2)) := by
  change (columnTerms (lam := squareShape) (.inr squareHigh,colorOf 4 2)).Perm _
  rw [columnTerms,upperTerms,square_sorting,squareHigh_initial,exchangePass,exchangePass,
    List.flatMap_singleton]
  exact listedExchange_perm _ _

/-- The digit test in two consecutive blocks of size two. -/
def keepSquare (p : ColoredTerm 4) : Bool :=
  decide (p.1 0 ≠ p.1 1 ∧ p.1 2 ≠ p.1 3)

/-- Equivalence with the actual blockwise distinctness test. -/
theorem keepSquare_iff (p : ColoredTerm 4) :
    keepSquare p = true ↔ BlockDistinct (partitionRow squareShape) p.1 := by
  rw [keepSquare,decide_eq_true_eq,relabel_distinct words22_rows]
  constructor
  · rintro ⟨ha,hb⟩ a i hi j hj he
    have hc : ∀ a : Fin 2, labelBlock 4 ![2,2] a =
        ![({0,1} : Finset (Fin 4)), {2,3}] a := by decide
    rw [hc] at hi hj
    fin_cases a <;> simp at hi hj <;>
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> grind
  · intro h
    exact ⟨fun he => (by decide : (0 : Fin 4) ≠ 1)
        (h 0 (by decide) (by decide) he),
      fun he => (by decide : (2 : Fin 4) ≠ 3) (h 1 (by decide) (by decide) he)⟩

/-- All retained terms including multiplicities and colors. -/
def squareKept : Fin 6 → List (ColoredTerm 4) :=
  ![[(squareDigits 0,colorOf 4 0)],[(squareDigits 0,colorOf 4 1)],
    [(squareDigits 0,colorOf 4 2)],[(squareDigits 1,colorOf 4 1)],
    [(squareDigits 1,colorOf 4 3)],
    [(![2,0,2,0],colorOf 4 3),(![2,1,1,0],colorOf 4 2),(![2,1,1,0],colorOf 4 3)]]

/-- The original columns with exactly the original discard rule. -/
theorem squareKept_perm (j : Fin 6) :
    ((columnTerms (squareColumn j)).filter keepSquare).Perm (squareKept j) := by
  fin_cases j
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  · apply (squareColumn_upper.filter _).trans
    apply List.Perm.of_eq
    decide

end LeanSF.QtKostka
