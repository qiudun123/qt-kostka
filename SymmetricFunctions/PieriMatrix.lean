module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Preorder.Finite

/-!
# Threshold determinant for the horizontal Pieri rule

Each row consists of zeros followed by ones. For the determinant to
be nonzero the first ones must occur in distinct columns, in order.
This argument also works in a ring with zero divisors.
-/

@[expose] public section

namespace LeanSF

variable {N : ℕ} {R : Type*} [CommRing R]

/-- The threshold matrix comparing two sequences of exponents. -/
def pieriMatrix (R : Type*) [CommRing R] (a b : Fin N → ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => if b j ≤ a i then 1 else 0

/-- Each row of a nonsingular threshold pattern has a first admissible column. -/
theorem pieriMatrix_first {a b : Fin N → ℕ} (hb : Antitone b)
    (hd : (pieriMatrix R a b).det ≠ 0) (i : Fin N) :
    ∃ c : Fin N, ∀ j, b j ≤ a i ↔ c ≤ j := by
  let s := Finset.univ.filter (fun j => b j ≤ a i)
  have hs : s.Nonempty := by
    by_contra h
    apply hd
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    have hn : ¬b j ≤ a i := fun e => h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
    exact ite_eq_right hn
  refine ⟨s.min' hs, fun j => ⟨fun h => Finset.min'_le s j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩), fun h => ?_⟩⟩
  exact (hb h).trans (Finset.mem_filter.mp (s.min'_mem hs)).2

/-- Nonvanishing forces every first admissible column to be on the diagonal. -/
theorem pieriMatrix_pattern {a b : Fin N → ℕ} (ha : Antitone a) (hb : Antitone b)
    (hd : (pieriMatrix R a b).det ≠ 0) : ∀ i j, b j ≤ a i ↔ i ≤ j := by
  choose c hc using pieriMatrix_first hb hd
  have hm : StrictMono c := by
    intro i k hik
    have hle := (hc i (c k)).mp (((hc k (c k)).mpr le_rfl).trans (ha hik.le))
    refine lt_of_le_of_ne hle fun he => hd (Matrix.det_zero_of_row_eq hik.ne ?_)
    funext j
    simp only [pieriMatrix, Matrix.of_apply, hc, he]
  rw [hm.eq_id] at hc
  exact hc

/-- The unit staircase pattern has determinant one and every other pattern has zero. -/
theorem det_pieriMatrix (R : Type*) [CommRing R] {a b : Fin N → ℕ}
    (ha : Antitone a) (hb : Antitone b) :
    (pieriMatrix R a b).det = if ∀ i j, b j ≤ a i ↔ i ≤ j then 1 else 0 := by
  by_cases h : ∀ i j, b j ≤ a i ↔ i ≤ j
  · have hu : (pieriMatrix R a b).IsUpperTriangular := by
      intro i j hj
      exact ite_eq_right (fun e => (not_le_of_gt hj) ((h i j).mp e))
    rw [ite_eq_left h, Matrix.det_of_isUpperTriangular hu]
    exact Finset.prod_eq_one fun i _ => ite_eq_left ((h i i).mpr le_rfl)
  rw [ite_eq_right h]
  exact of_not_not (fun hn => h (pieriMatrix_pattern ha hb hn))

end LeanSF
