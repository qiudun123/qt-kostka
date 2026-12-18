module

public import Papers.QtKostka.AttackChange
public import Papers.QtKostka.UpperLeg

/-!
# Counting the horizontal and oblique attacks

For a cell off the bottom row, its left neighbors correspond bijectively
to its outgoing oblique attacks. Its incoming oblique attacks are the
right neighbors of its upper neighbor, if present.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField SignedAlphabet
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ ρ : Nat.Partition n} {k : ℕ} {w : Fin n → Fin k} {u v x : Fin n}

/-- Earlier cells of the same row. -/
noncomputable def leftCells (μ : Nat.Partition n) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => RightOf μ j u

/-- Cell directly below a left neighbor gives a bijection to the outgoing oblique attacks. -/
theorem count_lower_left (hu : u ∈ descentDomain μ) :
    (Finset.univ.filter fun j => rowAt μ u = rowAt μ j + 1 ∧ colAt μ j < colAt μ u).card =
      (leftCells μ u).card := by
  symm
  have hd : ∀ j ∈ leftCells μ u, j ∈ descentDomain μ := by
    intro j hj
    rw [mem_descentDomain, (Finset.mem_filter.mp hj).2.1]
    exact mem_descentDomain.mp hu
  apply Finset.card_bij (fun j _ => lower μ j)
  · intro j hj
    obtain ⟨hr,hc⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨hr',hc'⟩ := lower_spec (hd j hj)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,by omega⟩
  · exact fun x hx y hy => lower_injective (hd x hx) (hd y hy)
  · intro j hj
    obtain ⟨hr,hc⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨x,hx⟩ := upperBox_nonempty (μ := μ) (u := j) (x := u) (by omega) hc.le
    obtain ⟨hr',hc'⟩ := mem_upperBox.mp hx
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr'.trans hr.symm,hc'.trans_lt hc⟩,
      (Finset.mem_filter.mp hx).2⟩

/-- Count the oblique attacks ending at u even if there is no upper neighbor. -/
theorem count_upper_right (μ : Nat.Partition n) (u : Fin n) :
    (Finset.univ.filter fun j => rowAt μ j = rowAt μ u + 1 ∧ colAt μ u < colAt μ j).card =
      ∑ j ∈ upperBox μ u, arm μ j := by
  by_cases h : (upperBox μ u).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨hr,hc⟩ := mem_upperBox.mp hx
    rw [upperBox_singleton hx, Finset.sum_singleton, arm]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro j _
    rw [RightOf, hr, hc, eq_comm (a := rowAt μ j)]
  rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro j hj
  obtain ⟨hr,hc⟩ := (Finset.mem_filter.mp hj).2
  exact h (upperBox_nonempty (μ := μ) (x := j) (u := u) (by omega) hc.le)

end LeanSF.QtKostka
