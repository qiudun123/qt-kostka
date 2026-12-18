module

public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max

/-! In a monotone finite sequence, the first index of a nonempty fiber equals the total size of earlier fibers. -/

@[expose] public section

namespace LeanSF.MonotoneFiniteFibers

theorem card_below_eq_first_index {m n : ℕ} (f : Fin m → Fin n) (hf : Monotone f) (r : Fin n)
    (hne : (Finset.univ.filter (fun i => f i = r)).Nonempty) :
    (Finset.univ.filter (fun i => f i < r)).card =
      ((Finset.univ.filter (fun i => f i = r)).min' hne).val := by
  let S := Finset.univ.filter (fun i => f i = r)
  let k := S.min' hne
  have hk : f k = r := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  have he : Finset.univ.filter (fun i => f i < r) = Finset.Iio k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · intro hi
      by_contra hn
      have hle := hf (le_of_not_gt hn)
      rw [hk] at hle
      exact (not_lt_of_ge hle) hi
    · intro hi
      have hle := hf hi.le
      rw [hk] at hle
      by_contra hn
      have heq : f i = r := le_antisymm hle (le_of_not_gt hn)
      have his : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      exact (not_lt_of_ge (Finset.min'_le S i his)) hi
  rw [he]
  exact Fin.card_Iio k

theorem prefix_card_eq_first_index {m n : ℕ} (f : Fin m → Fin n) (hf : Monotone f) (r : Fin n)
    (hne : (Finset.univ.filter (fun i => f i = r)).Nonempty) :
    (∑ a ∈ Finset.Iio r, (Finset.univ.filter (fun i => f i = a)).card) =
      ((Finset.univ.filter (fun i => f i = r)).min' hne).val := by
  have h := Finset.sum_card_fiberwise_eq_card_filter Finset.univ (Finset.Iio r) f
  simp only [Finset.mem_Iio] at h
  exact h.trans (card_below_eq_first_index f hf r hne)

end LeanSF.MonotoneFiniteFibers
