module

public import Papers.QtKostka.AllTableaux
public import Papers.QtKostka.SequenceSeries

/-!
# Finite principal specialization

Evaluation at the geometric progression of length b+1 gives the
weight sum over all semistandard tableaux. Numbering the boxes splits
it into sums with prescribed rises. The one-row case is unrestricted.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {R : Type*} [CommRing R] {z : R} {r : ℕ}

/-- Specialization to the finite alphabet (1,z,...,z^b). -/
noncomputable def principalEval (z : R) (b : ℕ) : SymmetricFunction R →ₐ[R] R :=
  (MvPolynomial.aeval fun i : Fin (b+1) => z ^ i.val).comp
    ((MvPolynomial.symmetricSubalgebra (Fin (b+1)) R).val.comp (specialize R (b+1)))

/-- Geometric evaluation of a Schur function counts the sums of the zero-based entries. -/
theorem principalEval_schur (z : R) (b : ℕ) (lam : Nat.Partition n) :
    principalEval z b (schur R lam) =
      ∑ w : AllSSYT lam (b+1), z ^ (∑ i, (w.val i).val) := by
  change MvPolynomial.aeval (fun i : Fin (b+1) => z ^ i.val)
    (specialize R (b+1) (schur R lam)).val = _
  rw [specialize_schur_tableaux, map_sum]
  simp only [map_prod, MvPolynomial.aeval_X, Finset.prod_pow_eq_pow_sum]

/-- The disjoint union according to the standardization. -/
theorem principalEval_cutSeries (z : R) (b : ℕ) (lam : Nat.Partition n) :
    principalEval z b (schur R lam) = ∑ x : SYT lam, cutSeries z n (tableauDes x) b := by
  rw [principalEval_schur, ← Equiv.sum_comp (numberBoxes lam (b+1)).symm
    (fun w => z ^ (∑ i, (w.val i).val)), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro v _
  exact congrArg (fun a => z ^ a) (fillTableau_sum x v)

/-- In every truncation the cleared Schur specialization is the cocharge polynomial. -/
theorem principalEval_cocharge (hz : z^(r+1) = 0) (lam : Nat.Partition n) (hb : r + n ≤ b) :
    principalEval z b (schur R lam) * qProduct z n =
      ∑ x : SYT lam, z ^ cocharge x := by
  rw [principalEval_cutSeries, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  have hc := Finset.card_le_univ (tableauDes x)
  rw [Fintype.card_fin] at hc
  exact cutSeries_stable hz n (tableauDes x) (by omega)

/-- Every box of the single-row shape is at height zero. -/
theorem rowAt_single (i : Fin n) : rowAt (Nat.Partition.indiscrete n) i = 0 := by
  let u := reading (Nat.Partition.indiscrete n) i
  let c := u.val
  have h : c ∈ YoungDiagram.ofPartition (Nat.Partition.indiscrete n) := u.property
  rw [partitionDiagram_indiscrete, mem_rectangleDiagram] at h
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h.1)

/-- Semistandardness for a single row reduces to the weak sequence condition. -/
theorem semistandard_single (w : Fin n → Fin k) :
    SemistandardWord (Nat.Partition.indiscrete n) w ↔ Monotone w := by
  constructor
  · intro h i j hij
    rcases hij.eq_or_lt with he | he
    · exact le_of_eq (congrArg w he)
    rcases (index_lt_iff (Nat.Partition.indiscrete n) i j).mp he with ha | ⟨ha,hb⟩
    · rw [rowAt_single, rowAt_single] at ha
      exact (lt_irrefl _ ha).elim
    · exact h.1 ha hb
  · intro h
    refine ⟨fun i j hr hc => h ((index_lt_iff _ i j).mpr (.inr ⟨hr,hc⟩)).le,?_⟩
    intro i j hr _
    rw [rowAt_single, rowAt_single] at hr
    exact (lt_irrefl _ hr).elim

/-- Complete symmetric functions specialize to the rectangular weak sequence sums. -/
theorem principalEval_complete (z : R) (b m : ℕ) :
    principalEval z b (complete R m) = blockSeries z m b := by
  rw [← schur_indiscrete, principalEval_schur, blockSeries]
  apply Fintype.sum_equiv ((Equiv.refl _).subtypeEquiv (fun w => semistandard_single w))
  intro w
  rfl

end LeanSF.QtKostka
