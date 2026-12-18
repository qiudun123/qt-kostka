module

public import Papers.QtKostka.OutputValues

/-!
# Oddness and last positions

For all rows strictly preceding the target we have complete color lines.
On the target itself only its first color is constrained. This is why
we use a nonzero entry in one direction and normalize in the other.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {lam μ : Nat.Partition n} {D : Finset (Fin n)} {s : ℤ}
  {S : Finset (TableColumn lam)}

/-- The line comparison on a fixed fiber reverses the filling order. -/
theorem output_row_order (v w : ContentFiber μ (partitionRow lam) D) (c : Color n) :
    RowBefore (lam := lam) μ (.inl v.val,c) (.inl w.val,zeroColor n) ↔
      fillingKey μ (standardize w.val.val) < fillingKey μ (standardize v.val.val) := by
  simp only [rowBefore_output, fillingKey_lt_iff, descents_standardize, v.property,
    w.property, true_and]

/-- All preceding rows are even exactly when the higher flags hold and the
earlier position tuples on this fiber have zero output value. -/
theorem preceding_even_iff (w : ContentFiber μ (partitionRow lam) D) :
    (∀ r : TableRow lam, RowBefore μ r (.inl w.val,zeroColor n) → rowBit μ S r = 0) ↔
      HigherFlags μ D S ∧
        ∀ v : ContentFiber μ (partitionRow lam) D,
          positionKey (standardize v.val.val) < positionKey (standardize w.val.val) →
            outputValues μ D S v = 0 := by
  have hh := higherFlags_iff (μ := μ) (S := S) w.val
  rw [w.property] at hh
  constructor
  · intro h
    refine ⟨hh.mpr fun y c he => h _ he, ?_⟩
    intro v hv
    apply lineValue_eq_zero.mpr
    intro c
    exact h _ ((rowBefore_output μ v.val w.val c).mpr (.inr ⟨v.property.trans w.property.symm,hv⟩))
  · rintro ⟨hf,hv⟩ ⟨v | y,c⟩ he
    · rw [rowBefore_output, w.property] at he
      rcases he with hd | ⟨hd,ho⟩
      · exact lineValue_eq_zero.mp (lineValue_output_zero hf v hd) c
      · exact lineValue_eq_zero.mp (hv ⟨v,hd⟩ ho) c
    · exact hh.mp hf y c he

/-- An actual witness in Definition 2.9 gives a nonzero last entry in E. -/
theorem oddFilling_last (w : ContentFiber μ (partitionRow lam) D)
    (hs : s = (n.choose 2 : ℤ) - fillingDegree μ w.val.val)
    (hw : OddFilling (lam := lam) μ w.val) :
    w ∈ outputLast μ D (partitionRow lam) (partitionRow lam.conjugate) (sortingSteps lam) s := by
  obtain ⟨S,hS,hp,hb⟩ := (oddFilling_iff (lam := lam) hs).mp hw
  obtain ⟨hf,hv⟩ := (preceding_even_iff w).mp hp
  exact mem_outputLast.mpr
    ⟨_, outputValues_mem hS hf, lineValue_ne_zero_of_odd hb, hv⟩

/-- A normalized last entry yields one set of columns satisfying every required parity. -/
theorem oddFilling_of_last (w : ContentFiber μ (partitionRow lam) D)
    (hs : s = (n.choose 2 : ℤ) - fillingDegree μ w.val.val)
    (hw : w ∈ outputLast μ D (partitionRow lam) (partitionRow lam.conjugate) (sortingSteps lam) s) :
    OddFilling (lam := lam) μ w.val := by
  obtain ⟨v,hv,hw,hz⟩ := outputLast_normalized hw
  obtain ⟨S,hS,hf,rfl⟩ := outputValues_realize (lam := lam) hv
  exact (oddFilling_iff hs).mpr
    ⟨S,hS,(preceding_even_iff w).mpr ⟨hf,hz⟩,firstBit_of_lineValue_one hw⟩

/-- Equation (91), with the actual incidence table on the left. -/
theorem oddFilling_iff_last (w : ContentFiber μ (partitionRow lam) D)
    (hs : s = (n.choose 2 : ℤ) - fillingDegree μ w.val.val) :
    OddFilling (lam := lam) μ w.val ↔
      w ∈ outputLast μ D (partitionRow lam) (partitionRow lam.conjugate) (sortingSteps lam) s :=
  ⟨oddFilling_last w hs, oddFilling_of_last w hs⟩

end LeanSF.QtKostka
