module

public import Papers.QtKostka.InversionSplit

/-!
# The involution with two prescribed matchings

After the flip, the same final failure and both required sets
remain valid. The number of other inversions stays fixed and the
Jacobi-Trudi coefficient changes sign.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {μ : Nat.Partition n} {i : Fin (k-1)} {p : Fin n} {w v : Fin n → Fin k} {D : Finset (Fin n)} {B : Finset (Fin n × Fin n)}

/-- Free positions after the vertical choices. -/
noncomputable def available (μ : Nat.Partition n) (p : Fin n) (i : Fin (k-1))
    (D : Finset (Fin n)) (w : Fin n → Fin k) :=
  unpaired (activePrefix p i w) (chosenVertical μ D (activePrefix p i w))

/-- The attacking inversions available for the second choice. -/
noncomputable def availableAttacks (μ : Nat.Partition n) (p : Fin n) (i : Fin (k-1))
    (D : Finset (Fin n)) (w : Fin n → Fin k) :=
  freeAttacks μ w (available μ p i D w)

/-- Flip both letters on the positions unused by the selected pairs. -/
noncomputable def turnPrefix (μ : Nat.Partition n) (p : Fin n) (i : Fin (k-1))
    (D : Finset (Fin n)) (B : Finset (Fin n × Fin n)) (w : Fin n → Fin k) :=
  flipLetters i (unpaired (available μ p i D w) B) w

/-- The active positions do not change. -/
theorem turnPrefix_recolors :
    Recolors p i w (turnPrefix μ p i D B w) :=
  flipLetters_recolors ((unpaired_subset _ _).trans (unpaired_subset _ _))

/-- The same free set after the first matching. -/
theorem available_turn :
    available μ p i D (turnPrefix μ p i D B w) = available μ p i D w := by
  have h : activePrefix p i (turnPrefix μ p i D B w) = activePrefix p i w :=
    turnPrefix_recolors.1
  rw [available,h]
  rfl

/-- The involution has no dependence on the intermediate word. -/
theorem turnPrefix_twice :
    turnPrefix μ p i D B (turnPrefix μ p i D B w) = w := by
  rw [turnPrefix,available_turn]
  exact flipLetters_twice _ _ _

/-- No covered endpoint is changed. -/
theorem turnPrefix_fixed (a : Fin n) (ha : a ∉ available μ p i D w) :
    turnPrefix μ p i D B w a = w a :=
  flipLetters_fixed (fun hg => ha (unpaired_subset _ _ hg))

/-- All chosen attacks remain valid choices. -/
theorem availableAttacks_turn (hB : B ⊆ availableAttacks μ p i D w) :
    B ⊆ availableAttacks μ p i D (turnPrefix μ p i D B w) := by
  rw [availableAttacks,available_turn]
  exact attacks_preserved hB i

/-- Every required vertical descent is still present. -/
theorem descents_turn (hm : width μ ≤ 2) (hf : FinalFailure p i w)
    (hD : D ⊆ descents μ w) : D ⊆ descents μ (turnPrefix μ p i D B w) :=
  vertical_preserved hm hf hD turnPrefix_recolors turnPrefix_fixed

/-- The other inversions have unchanged total, including those at middle positions. -/
theorem outsideCount_turn (hm : width μ ≤ 2) (hf : FinalFailure p i w)
    (hD : D ⊆ descents μ w) :
    outsideCount μ (available μ p i D (turnPrefix μ p i D B w)) (turnPrefix μ p i D B w) =
      outsideCount μ (available μ p i D w) w := by
  let v := turnPrefix μ p i D B w
  have hv : Recolors p i w v := turnPrefix_recolors
  have hd : D ⊆ descents μ v := descents_turn hm hf hD
  change outsideCount μ (available μ p i D v) v = _
  have hu : available μ p i D v = available μ p i D w := available_turn
  rw [outsideCount_eq (F := available μ p i D v) hm (verticalPairs_chosen hd _)
      (vertical_matching hd p i) rfl,
    outsideCount_eq (F := available μ p i D w) hm (verticalPairs_chosen hD _)
      (vertical_matching hD p i) rfl,
    hu,hv.1,hv.fixedAttacks_eq hm hf (turnPrefix_fixed (B := B) (D := D))]

/-- The determinant sign on every decorated word. -/
theorem staircaseSign_turn (hm : width μ ≤ 2) (hD : D ⊆ descents μ w)
    (hf : FinalFailure p i w) (hB : B ⊆ availableAttacks μ p i D w) (r : Fin k → ℕ) :
    staircaseSign r (turnPrefix μ p i D B w) = -staircaseSign r w :=
  staircaseSign_swap r (left_lt_right i).ne
    (matching_flip_shifted hf (vertical_matching hD p i)
      (attack_matching hm (unpaired_subset _ _) hB))

end LeanSF.QtKostka
