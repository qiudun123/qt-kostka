module

public import Papers.QtKostka.OddPosition

/-!
# Counting odd fillings by the rank of the actual sorting map

This step uses only the incidence procedure, the descent filtrations and
the linear maps. The identification of the rank with a Schur coefficient
is a separate representation-theoretic statement.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Module
open scoped Classical

variable {n d : ℕ} {s : ℤ} {lam μ : Nat.Partition n} {D : Finset (Fin n)}

/-- Odd fillings of one degree and descent set with the prescribed content. -/
noncomputable def exactOdd (lam μ : Nat.Partition n) (d : ℕ) (D : Finset (Fin n)) :
    Finset (ContentFiber μ (partitionRow lam) D) :=
  (exactContent μ d D (partitionRow lam)).filter fun w => OddFilling (lam := lam) μ w.val

/-- Membership is the original conjunction of degree and oddness. -/
theorem mem_exactOdd {w : ContentFiber μ (partitionRow lam) D} :
    w ∈ exactOdd lam μ d D ↔ fillingDegree μ w.val.val = d ∧ OddFilling (lam := lam) μ w.val := by
  simp only [exactOdd, exactContent, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The prescribed degree part of the last positions consists exactly of the odd fillings. -/
theorem exactOdd_eq_filter (lam μ : Nat.Partition n) (D : Finset (Fin n))
    (hs : s = (n.choose 2 : ℤ) - d) :
    exactOdd lam μ d D =
      (outputLast μ D (partitionRow lam) (partitionRow lam.conjugate) (sortingSteps lam) s).filter
        (fun w => (fillingDegree μ w.val.val : ℤ) = d) := by
  ext w
  rw [mem_exactOdd, Finset.mem_filter, Int.ofNat_inj]
  conv_rhs => rw [and_comm]
  apply and_congr_right
  intro he
  exact oddFilling_iff_last w (by rw [he, hs])

/-- The exact difference of last-position sets asserted just before Equation (91). -/
theorem exactOdd_eq_sdiff (lam μ : Nat.Partition n) (D : Finset (Fin n))
    (hs : s = (n.choose 2 : ℤ) - d) :
    exactOdd lam μ d D =
      outputLast μ D (partitionRow lam) (partitionRow lam.conjugate) (sortingSteps lam) s \
        lowerLast μ D (partitionRow lam) s := by
  rw [exactOdd_eq_filter lam μ D hs, outputLast_sdiff μ D (rows_total lam),
    show (n.choose 2 : ℤ) - s = d by omega]

/-- The number of odd fillings is the rank of the partition sorting map on the graded fiber. -/
theorem exactOdd_card_rank (lam μ : Nat.Partition n) (d : ℕ) (D : Finset (Fin n)) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    (exactOdd lam μ d D).card = finrank (ColorField n)
      (LinearMap.range (partitionSortingMap lam (tau n) (firstGraded μ D d))) := by
  rw [exactOdd_eq_filter lam μ D (s := (n.choose 2 : ℤ) - d) rfl]
  exact partitionOutput_count lam μ D rfl

/-- The same count as the dimension difference, without any assumption on d or the fiber. -/
theorem exactOdd_card_difference (lam μ : Nat.Partition n) (D : Finset (Fin n))
    (hs : s = (n.choose 2 : ℤ) - d) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    (exactOdd lam μ d D).card = finrank (ColorField n) (partitionOutput lam μ D s) -
      finrank (ColorField n) (lowerSpace μ D (partitionRow lam) s) := by
  rw [exactOdd_eq_sdiff lam μ D hs]
  exact card_outputLast_sdiff μ D _ _ _ s

end LeanSF.QtKostka
