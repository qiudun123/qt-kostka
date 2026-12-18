module

public import Papers.QtKostka.HookWitness
public import Papers.QtKostka.CochargeOdd
import Mathlib.Tactic.FinCases

/-!
# Checking displayed tableaux and their cocharges

A certificate specifies both directions of the numbering permutation.
The row and column conditions are checked on a diagram already
identified with the canonical reading order.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}

/-- Construct a standard tableau from both words and the verified coordinates of all boxes. -/
def displayedSYT (lam : Nat.Partition n) (r c : Fin n → ℕ)
    (hc : ∀ i, rowAt lam i = r i ∧ colAt lam i = c i) (v p : Fin n → Fin n)
    (h₁ : ∀ i, p (v i) = i) (h₂ : ∀ i, v (p i) = i)
    (hr : ∀ i j, r i = r j → c i < c j → v i < v j)
    (hv : ∀ i j, r i < r j → c i = c j → v i < v j) : SYT lam := by
  refine ⟨⟨v,p,h₁,h₂⟩,?_,?_⟩
  · intro i j hi hj
    rw [(hc i).1, (hc j).1] at hi
    rw [(hc i).2, (hc j).2] at hj
    exact hr i j hi hj
  · intro i j hi hj
    rw [(hc i).1, (hc j).1] at hi
    rw [(hc i).2, (hc j).2] at hj
    exact hv i j hi hj

/-- An explicit descent test using only the position of each label. -/
def descentsOfPositions (p : Fin n → Fin n) : Finset (Fin (n-1)) :=
  Finset.univ.filter fun i => p (right i) < p (left i)

/-- Use the displayed inverse rather than inspecting a standardization by choice. -/
theorem descentsOfPositions_eq (x : SYT lam) :
    tableauDes x = descentsOfPositions x.val.symm := by
  ext i
  rw [mem_tableauDes, descentsOfPositions, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- Exact comparison of existence on each side of the cocharge identity. -/
theorem odd_at_degree (lam μ : Nat.Partition n) (d : ℕ) :
    (∃ w : OutputWord lam, OddFilling μ w ∧ fillingDegree μ w.val = d) ↔
      ∃ x : SYT lam, cocharge x = d := by
  have h := congrArg (fun m : ℕ => 0 < m) (cochargeLevel_card lam μ d).symm
  simpa only [Finset.card_pos, Finset.Nonempty, oddLevel, oddWords, cochargeLevel,
    Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] using h

/-- When the degree determines the word, its oddness is characterized by a tableau. -/
theorem oddFilling_of_unique_degree (w : OutputWord lam)
    (hu : ∀ v : OutputWord lam, fillingDegree μ v.val = fillingDegree μ w.val → v = w) :
    OddFilling μ w ↔ ∃ x : SYT lam, cocharge x = fillingDegree μ w.val := by
  rw [← odd_at_degree lam μ]
  refine ⟨fun h => ⟨w,h,rfl⟩,?_⟩
  rintro ⟨v,hv,he⟩
  exact hu v he ▸ hv

end LeanSF.QtKostka
