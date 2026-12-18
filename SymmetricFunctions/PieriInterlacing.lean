module

public import SymmetricFunctions.PieriMatrix
public import SymmetricFunctions.PartitionDominance
public import SymmetricFunctions.SchurAlternant

/-!
# Interlacing of partition rows

A horizontal strip extends each row without going beyond the old end
of the preceding row. Zero padding handles all lengths uniformly.
-/

@[expose] public section

namespace LeanSF

variable {m n N : ℕ}

/-- The larger partition ν is obtained from μ by adding a horizontal strip.
The order of the arguments is inner shape, then outer shape. -/
def HorizontalStrip (μ : Nat.Partition m) (ν : Nat.Partition n) : Prop :=
  ∀ i : ℕ, partitionPaddedRow μ i ≤ partitionPaddedRow ν i ∧
    partitionPaddedRow ν (i+1) ≤ partitionPaddedRow μ i

/-- Exponents interleave after adding the strictly decreasing staircase. -/
theorem HorizontalStrip.pattern {μ : Nat.Partition m} {ν : Nat.Partition n}
    (h : HorizontalStrip μ ν) (i j : Fin N) :
    partitionAlternantExponent μ N j ≤ partitionAlternantExponent ν N i ↔ i ≤ j := by
  constructor
  · intro he
    by_contra hn
    have hl : j.val + 1 ≤ i.val := Nat.succ_le_of_lt (lt_of_not_ge hn)
    have hv := ((partitionPaddedRow_antitone ν) hl).trans (h j.val).2
    have hr : i.rev.val < j.rev.val := Fin.rev_strictAnti (lt_of_not_ge hn)
    exact (not_le_of_gt (Nat.add_lt_add_of_le_of_lt hv hr)) he
  · intro hij
    exact Nat.add_le_add (((partitionPaddedRow_antitone μ)
      (show i.val ≤ j.val from hij)).trans (h i.val).1)
        (show j.rev.val ≤ i.rev.val from Fin.rev_strictAnti.antitone hij)

/-- The finite exponent test recovers all padded rows, including those outside the alphabet. -/
theorem horizontalStrip_of_pattern {μ : Nat.Partition m} {ν : Nat.Partition n}
    (hm : partitionLength μ ≤ N) (hn : partitionLength ν ≤ N)
    (h : ∀ i j : Fin N, partitionAlternantExponent μ N j ≤
      partitionAlternantExponent ν N i ↔ i ≤ j) : HorizontalStrip μ ν := by
  intro i
  constructor
  · by_cases hi : i < N
    · exact Nat.le_of_add_le_add_right ((h ⟨i,hi⟩ ⟨i,hi⟩).mpr le_rfl)
    rw [partitionPaddedRow_eq_zero μ (by omega)]
    exact Nat.zero_le _
  · by_cases hi : i+1 < N
    · have hl := lt_of_not_ge (mt (h ⟨i+1,hi⟩ ⟨i,by omega⟩).mp
        (not_le_of_gt (show (⟨i,by omega⟩ : Fin N) < ⟨i+1,hi⟩ from Nat.lt_succ_self i)))
      simp only [partitionAlternantExponent, Fin.rev, Fin.val_mk] at hl
      omega
    rw [partitionPaddedRow_eq_zero ν (by omega)]
    exact Nat.zero_le _

/-- Sum of the exponents in the alternant numerator of the stable Schur function. -/
theorem partitionAlternantExponent_sum (μ : Nat.Partition m) (h : partitionLength μ ≤ N) :
    ∑ i, partitionAlternantExponent μ N i = m + ∑ i : Fin N, i.rev.val := by
  unfold partitionAlternantExponent
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (partitionPaddedRow μ) N,
    ← partitionRowPrefix, partitionRowPrefix_stable μ h]

end LeanSF
