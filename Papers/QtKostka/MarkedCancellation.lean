module

public import Papers.QtKostka.ExactMarks
public import Papers.QtKostka.TurnPrefix

/-!
# Cancellation with chosen descents and attacks

First fix the chosen descents and the inversion count outside the
available attacks. A second prescribed subset then permits the
involution. Remove the prescriptions by exact incidence.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {μ : Nat.Partition n} {i : Fin (k-1)} {p : Fin n} {w v : Fin n → Fin k} {D : Finset (Fin n)}

/-- A bad suffix, some required descents, and a fixed count away from free edges. -/
noncomputable def markedWords (μ : Nat.Partition n) (p : Fin n) (i : Fin (k-1))
    (D : Finset (Fin n)) (b : ℕ) : Finset (Fin n → Fin k) :=
  Finset.univ.filter fun w => FinalFailure p i w ∧ D ⊆ descents μ w ∧
    outsideCount μ (available μ p i D w) w = b

/-- Cancellation with both subsets prescribed. -/
theorem prescribed_zero (hm : width μ ≤ 2) (p : Fin n) (i : Fin (k-1))
    (D : Finset (Fin n)) (b : ℕ) (r : Fin k → ℕ) (B : Finset (Fin n × Fin n)) :
    ∑ u ∈ (markedWords μ p i D b).filter (fun u => B ⊆ availableAttacks μ p i D u),
      staircaseSign r u = 0 := by
  apply zero_of_sign_flip (turnPrefix μ p i D B)
  · intro u hu
    simp only [markedWords,Finset.mem_filter,Finset.mem_univ,true_and] at hu ⊢
    obtain ⟨⟨hf,hd,hc⟩,hb⟩ := hu
    exact ⟨⟨turnPrefix_recolors.finalFailure hf,descents_turn hm hf hd,
      (outsideCount_turn hm hf hd).trans hc⟩,availableAttacks_turn hb⟩
  · exact fun _ _ => turnPrefix_twice
  · intro u hu
    simp only [markedWords,Finset.mem_filter,Finset.mem_univ,true_and] at hu
    exact staircaseSign_turn hm hu.1.2.1 hu.1.1 hu.2 r

/-- The signed total vanishes with the entire available attack set specified. -/
theorem all_attacks_zero (hm : width μ ≤ 2) (p : Fin n) (i : Fin (k-1))
    (D : Finset (Fin n)) (b : ℕ) (r : Fin k → ℕ) (B : Finset (Fin n × Fin n)) :
    ∑ u ∈ (markedWords μ p i D b).filter (fun u => availableAttacks μ p i D u = B),
      staircaseSign r u = 0 :=
  zero_exact_marks (availableAttacks μ p i D) (prescribed_zero hm p i D b r) B

/-- On those words the inversion count is determined by b and the size of B. -/
theorem marked_inversion {b : ℕ} {B : Finset (Fin n × Fin n)}
    (hw : w ∈ markedWords μ p i D b) (hb : availableAttacks μ p i D w = B) :
    inversionCount μ w = b + B.card := by
  have he := (Finset.mem_filter.mp hw).2.2.2
  rw [← outsideCount_add μ (available μ p i D w) w,he,← hb]
  rfl

/-- Require a full inversion count while keeping just a subset of vertical descents. -/
theorem prescribed_descent_zero (hm : width μ ≤ 2) (p : Fin n) (i : Fin (k-1))
    (D : Finset (Fin n)) (a : ℕ) (r : Fin k → ℕ) :
    ∑ u ∈ (Finset.univ.filter (fun u => FinalFailure p i u ∧ inversionCount μ u = a)).filter
      (fun u => D ⊆ descents μ u), staircaseSign r u = 0 := by
  apply zero_of_fiber_sums (fun u => outsideCount μ (available μ p i D u) u)
  intro b
  apply zero_of_fiber_sums (availableAttacks μ p i D)
  intro B
  have he :
      (((Finset.univ.filter (fun u => FinalFailure p i u ∧ inversionCount μ u = a)).filter
        (fun u => D ⊆ descents μ u)).filter
          (fun u => outsideCount μ (available μ p i D u) u = b)).filter
            (fun u => availableAttacks μ p i D u = B) =
      ((markedWords μ p i D b).filter (fun u => availableAttacks μ p i D u = B)).filter
        (fun _ => b + B.card = a) := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨⟨⟨hf,ha⟩,hd⟩,hc⟩,hb⟩
      have hu : u ∈ markedWords μ p i D b :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf,hd,hc⟩
      exact ⟨⟨hu,hb⟩,(marked_inversion hu hb).symm.trans ha⟩
    · rintro ⟨⟨hu,hb⟩,ha⟩
      obtain ⟨hf,hd,hc⟩ := (Finset.mem_filter.mp hu).2
      exact ⟨⟨⟨⟨hf,(marked_inversion hu hb).trans ha⟩,hd⟩,hc⟩,hb⟩
  rw [he]
  by_cases ht : b + B.card = a
  · simpa [ht] using all_attacks_zero hm p i D b r B
  · simp [ht]

end LeanSF.QtKostka
