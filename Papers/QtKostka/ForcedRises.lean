module

public import Papers.QtKostka.Cocharge

/-!
# Removing the forced rises

The running number of forced rises changes by zero or one at every
step. Its sum gives the shift. Subtraction is exact at each position,
and the last position accounts for the change of the upper bound.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FundamentalPolynomials FundamentalWords FiniteWordAdjacency
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {A : Finset (Fin (n-1))}

/-- The number of required rises strictly before position i. -/
noncomputable def cutLevel (A : Finset (Fin (n-1))) (i : Fin n) : ℕ := (prefixCuts A i).card

/-- The prescribed step between consecutive positions. -/
theorem cutLevel_step (A : Finset (Fin (n-1))) (i : Fin (n-1)) :
    cutLevel A (right i) = cutLevel A (left i) + if i ∈ A then 1 else 0 := by
  unfold cutLevel
  rw [prefixCuts_right]
  have hn : i ∉ prefixCuts A (left i) := by simp [mem_prefixCuts, left]
  split <;> simp [Finset.card_insert_of_notMem hn]

/-- The total contribution of the prescribed steps is the cocharge weight. -/
theorem sum_cutLevel (n : ℕ) (A : Finset (Fin (n-1))) :
    (∑ i : Fin n, cutLevel A i) = descentWeight (n := n) A := by
  simp only [cutLevel, prefixCuts, Finset.card_filter]
  rw [Finset.sum_comm, descentWeight]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.card_filter]
  have he : (Finset.univ.filter fun i : Fin n => j.val < i.val) = Finset.Ioi (left j) := by
    ext i
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), Finset.mem_Ioi]
    rfl
  rw [he, Fin.card_Ioi]
  simp only [left]
  omega

/-- The subtracted sequence remains weakly increasing before any bound is imposed. -/
theorem subtractCuts_mono {v : Fin n → ℕ} (hv : IsOrdinary A v) :
    Monotone (fun i => v i - cutLevel A i) := by
  apply (monotone_iff_adjacent _).mpr
  intro i
  have h := (isOrdinary_iff_adjacent A v).mp hv i
  rw [cutLevel_step]
  split_ifs with hiA
  · have ht := h.2 hiA
    omega
  · omega

/-- Nonnegativity before subtraction, including the first entry. -/
theorem cutLevel_le {v : Fin n → ℕ} (hv : IsOrdinary A v) (i : Fin n) :
    cutLevel A i ≤ v i := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero =>
    have he : prefixCuts A (⟨0,hi⟩ : Fin n) = ∅ := by
      ext j
      simp [mem_prefixCuts]
    rw [cutLevel, he, Finset.card_empty]
    exact Nat.zero_le _
  | succ i ih =>
    let j : Fin (n-1) := ⟨i, by omega⟩
    have hl : cutLevel A (left j) ≤ v (left j) := ih (by omega)
    have hs := (isOrdinary_iff_adjacent A v).mp hv j
    change cutLevel A (right j) ≤ v (right j)
    rw [cutLevel_step]
    split_ifs with hiA
    · have ht := hs.2 hiA
      omega
    · omega

/-- The final entry bounds every digit after subtraction of the prescribed rises. -/
theorem subtractCuts_le {v : Fin n → ℕ} (hv : IsOrdinary A v) (hb : ∀ i, v i ≤ b) (i : Fin n) :
    v i - cutLevel A i ≤ b - A.card := by
  let j : Fin n := ⟨n - 1, by have := i.isLt; omega⟩
  have he : prefixCuts A j = A := by
    ext a
    rw [mem_prefixCuts, and_iff_left (show a.val < j.val from a.isLt)]
  have h := subtractCuts_mono hv (show i ≤ j by simp only [Fin.le_def,j]; omega)
  change v i - cutLevel A i ≤ v j - (prefixCuts A j).card at h
  rw [he] at h
  exact h.trans (Nat.sub_le_sub_right (hb j) _)

end LeanSF.QtKostka
