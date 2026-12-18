module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-! The actual sum of k distinct natural numbers is at least 0 + ... + (k-1). -/

@[expose] public section

namespace LeanSF

theorem fin_strictMono_nat_ge_index {N : ℕ} (f : Fin N → ℕ) (hf : StrictMono f)
    (i : Fin N) : i.val ≤ f i := by
  have h : ∀ k (hk : k < N), k ≤ f ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk0 : k < N := by omega
      have hle := ih hk0
      have hlt := hf (show (⟨k, hk0⟩ : Fin N) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      omega
  exact h i.val i.isLt

theorem sum_range_card_le_nat_sum (s : Finset ℕ) :
    (∑ j ∈ Finset.range s.card, j) ≤ ∑ j ∈ s, j := by
  calc
    (∑ j ∈ Finset.range s.card, j) = ∑ i : Fin s.card, i.val :=
      (Fin.sum_univ_eq_sum_range (fun j => j) s.card).symm
    _ ≤ ∑ i : Fin s.card, s.orderEmbOfFin rfl i :=
      Finset.sum_le_sum (fun i _ => fin_strictMono_nat_ge_index _ (s.orderEmbOfFin rfl).strictMono i)
    _ = ∑ j ∈ Finset.univ.map (s.orderEmbOfFin rfl).toEmbedding, j :=
      (Finset.sum_map Finset.univ (s.orderEmbOfFin rfl).toEmbedding (fun j => j)).symm
    _ = ∑ j ∈ s, j := by rw [Finset.map_orderEmbOfFin_univ]

theorem sum_range_card_le_sum_injective {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ) (hf : Function.Injective f) :
    (∑ j ∈ Finset.range s.card, j) ≤ ∑ i ∈ s, f i := by
  have h := sum_range_card_le_nat_sum (s.image f)
  rwa [Finset.card_image_of_injective s hf, Finset.sum_image hf.injOn] at h

end LeanSF
