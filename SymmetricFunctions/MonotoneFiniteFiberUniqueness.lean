module

public import SymmetricFunctions.MonotoneFiniteFibers

/-! A monotone finite sequence is uniquely determined by the cardinalities of its fibers. -/

@[expose] public section

namespace LeanSF.MonotoneFiniteFibers

variable {m n : ℕ}

theorem card_le_eq_sum_fibers (f : Fin m → Fin n) (r : Fin n) :
    (Finset.univ.filter (fun i => f i ≤ r)).card =
      ∑ a ∈ Finset.Iic r, (Finset.univ.filter (fun i => f i = a)).card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter Finset.univ (Finset.Iic r) f
  simpa only [Finset.mem_Iic] using h.symm

theorem le_of_fiber_cards (f g : Fin m → Fin n) (hf : Monotone f) (hg : Monotone g)
    (hc : ∀ r, (Finset.univ.filter (fun i => f i = r)).card =
      (Finset.univ.filter (fun i => g i = r)).card) (i : Fin m) : f i ≤ g i := by
  by_contra hn
  have hgt : g i < f i := lt_of_not_ge hn
  have hsubg : Finset.Iic i ⊆ Finset.univ.filter (fun j => g j ≤ g i) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg (Finset.mem_Iic.mp hj)⟩
  have hsubf : Finset.univ.filter (fun j => f j ≤ g i) ⊆ Finset.Iio i := by
    intro j hj
    apply Finset.mem_Iio.mpr
    by_contra hji
    have hle := hf (le_of_not_gt hji)
    exact (not_lt_of_ge (hle.trans (Finset.mem_filter.mp hj).2)) hgt
  have hgcard := Finset.card_le_card hsubg
  have hfcard := Finset.card_le_card hsubf
  have hceq : (Finset.univ.filter (fun j => f j ≤ g i)).card =
      (Finset.univ.filter (fun j => g j ≤ g i)).card := by
    rw [card_le_eq_sum_fibers f, card_le_eq_sum_fibers g]
    exact Finset.sum_congr rfl (fun r _ => hc r)
  rw [Fin.card_Iic] at hgcard
  rw [Fin.card_Iio, hceq] at hfcard
  omega

theorem eq_of_fiber_cards (f g : Fin m → Fin n) (hf : Monotone f) (hg : Monotone g)
    (hc : ∀ r, (Finset.univ.filter (fun i => f i = r)).card =
      (Finset.univ.filter (fun i => g i = r)).card) : f = g := by
  funext i
  exact le_antisymm (le_of_fiber_cards f g hf hg hc i)
    (le_of_fiber_cards g f hg hf (fun r => (hc r).symm) i)

end LeanSF.MonotoneFiniteFibers
