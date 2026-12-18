module

public import Papers.QtKostka.ObliqueCounts

/-!
# The arm correction cancels the attack difference

Both the attack counts and the descent-arm correction change by
the difference of the two arm lengths. Subtract only after applying
the additive identity for each permutation.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField SignedAlphabet
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ ρ : Nat.Partition n} {k : ℕ} {w : Fin n → Fin k} {u v x : Fin n}

/-- Disjoint alternatives with arbitrary decisions on the combined attack predicate. -/
theorem attack_alternatives (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred (fun i => p i ∨ q i)] (h : ∀ i, p i → q i → False) :
    (Finset.univ.filter fun i => p i ∨ q i).card =
      (Finset.univ.filter p).card + (Finset.univ.filter q).card := by
  have heq : (Finset.univ.filter fun i => p i ∨ q i) =
      (Finset.univ.filter p) ∪ (Finset.univ.filter q) := by ext i; simp
  rw [heq, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun {i} ha hb =>
    h i (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

/-- Outgoing count as the arm plus the size of the segment on the left. -/
theorem outgoing_card (hu : u ∈ descentDomain μ) :
    (outgoing μ u).card = arm μ u + (leftCells μ u).card := by
  unfold outgoing Attacks
  rw [← count_lower_left hu]
  convert attack_alternatives (RightOf μ u)
    (fun j => rowAt μ u = rowAt μ j + 1 ∧ colAt μ j < colAt μ u)
    (fun _ ha hb => by have := ha.1; have := hb.1; omega) using 1
  · congr 1
    ext
    simp
  · rfl

/-- Incoming count as the same left segment plus the upper arm. -/
theorem incoming_card (μ : Nat.Partition n) (u : Fin n) :
    (incoming μ u).card = (leftCells μ u).card + ∑ j ∈ upperBox μ u, arm μ j := by
  unfold incoming Attacks
  rw [← count_upper_right]
  convert attack_alternatives (fun j => RightOf μ j u)
    (fun j => rowAt μ j = rowAt μ u + 1 ∧ colAt μ u < colAt μ j)
    (fun _ ha hb => by have := ha.1; have := hb.1; omega) using 1
  · congr 1
    ext
    simp
  · rfl

/-- After arm correction the inversion statistic is unchanged. -/
theorem IsTChoice.inversion_eq (h : IsTChoice μ w u) (b : Fin n → Bool) (hb : b u = false) :
    inversion μ (tRank w (flipSign u b)) = inversion μ (tRank w b) := by
  have hc := h.inversionCount_change b hb
  have hd := h.descent_change b hb (arm μ)
  rw [incoming_card, outgoing_card h.domain, ← inversion_add_arm, ← inversion_add_arm] at hc
  omega

end LeanSF.QtKostka
