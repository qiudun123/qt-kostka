module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A strict square-sum inequality for shifts of an antitone integer sequence. -/

@[expose] public section

namespace LeanSF

theorem permutation_shift_sum {m : ℕ} (a : Fin m → ℤ) (σ : Equiv.Perm (Fin m)) :
    ∑ i, (a i - (i : ℕ) + (σ i : ℕ)) = ∑ i, a i := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp σ (fun i : Fin m => (i : ℤ))]
  omega

theorem antitone_permutation_square_lt {m : ℕ} (a : Fin m → ℤ) (ha : Antitone a)
    (σ : Equiv.Perm (Fin m)) (hσ : σ ≠ 1) :
    ∑ i, a i ^ 2 < ∑ i, (a i - (i : ℕ) + (σ i : ℕ)) ^ 2 := by
  have hanti : Antivary a (fun i : Fin m => (i : ℤ)) := by
    intro i j hij
    exact ha (show (i : ℕ) ≤ (j : ℕ) from Int.ofNat_le.mp hij.le)
  have hrearr : (∑ j, a j * (j : ℤ)) ≤ ∑ j, a j * (σ j : ℤ) := by
    simpa only [zsmul_eq_mul, Int.cast_id] using
      hanti.sum_smul_le_sum_smul_comp_perm (σ := σ)
  have hmoved : ∃ i, σ i ≠ i := by
    by_contra! h
    exact hσ (Equiv.ext h)
  obtain ⟨i, hi⟩ := hmoved
  have hdelta : (0 : ℤ) < ∑ j, ((σ j : ℤ) - (j : ℤ)) ^ 2 := by
    apply Finset.sum_pos'
    · intro j _
      exact sq_nonneg _
    · refine ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero ?_⟩
      intro hz
      have hv : (σ i : ℕ) = (i : ℕ) := by exact_mod_cast (sub_eq_zero.mp hz)
      exact hi (Fin.ext hv)
  have hid :
      (∑ j, (a j - (j : ℕ) + (σ j : ℕ)) ^ 2) - ∑ j, a j ^ 2 =
        (∑ j, ((σ j : ℤ) - (j : ℤ)) ^ 2) +
          2 * ((∑ j, a j * (σ j : ℤ)) - ∑ j, a j * (j : ℤ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  linarith

end LeanSF
