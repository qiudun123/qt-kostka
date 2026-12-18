module

public import Papers.QtKostka.VerticalMatching

/-!
# Matching the selected attacking inversions

On the free positions, the attacks selected from the inversion
set are disjoint thanks to the two uniqueness properties.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {μ : Nat.Partition n} {i : Fin (k-1)} {p : Fin n} {w v : Fin n → Fin k} {F V : Finset (Fin n)} {e : Fin n × Fin n} {B : Finset (Fin n × Fin n)}

/-- Inversions whose endpoints are both free. -/
noncomputable def freeAttacks (μ : Nat.Partition n) (w : Fin n → Fin k)
    (F : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (inversionPairs μ w).filter fun e => e.1 ∈ F ∧ e.2 ∈ F

/-- Free endpoints and the two conditions on the letters. -/
theorem mem_freeAttacks :
    e ∈ freeAttacks μ w F ↔ (Attacks μ e.1 e.2 ∧ w e.2 < w e.1) ∧ e.1 ∈ F ∧ e.2 ∈ F := by
  rw [freeAttacks,Finset.mem_filter,mem_inversionPairs]

/-- The second matching. -/
theorem attack_matching (hm : width μ ≤ 2) (hF : F ⊆ activePrefix p i w)
    (hB : B ⊆ freeAttacks μ w F) : LetterMatching i w F B := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨⟨_,hi⟩,ha,hb⟩ := mem_freeAttacks.mp (hB he)
    exact ⟨ha,hb,active_inversion (hF ha) (hF hb) hi⟩
  · intro e he f hf heq
    have ha := (mem_freeAttacks.mp (hB he)).1.1
    have hb := (mem_freeAttacks.mp (hB hf)).1.1
    rw [heq] at ha
    exact Prod.ext heq (attack_target_unique hm ha hb)
  · intro e he f hf heq
    have ha := (mem_freeAttacks.mp (hB he)).1.1
    have hb := (mem_freeAttacks.mp (hB hf)).1.1
    rw [heq] at ha
    exact Prod.ext (attack_source_unique hm ha hb) heq

/-- The second matching remains valid after flipping the remaining letters. -/
theorem attacks_preserved (hB : B ⊆ freeAttacks μ w F) (i : Fin (k-1)) :
    B ⊆ freeAttacks μ (flipLetters i (unpaired F B) w) F := by
  intro e he
  obtain ⟨h₁,h₂⟩ := paired_not_free he F
  rw [mem_freeAttacks,flipLetters_fixed h₁,flipLetters_fixed h₂]
  exact mem_freeAttacks.mp (hB he)

end LeanSF.QtKostka
