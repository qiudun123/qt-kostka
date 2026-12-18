module

public import Papers.QtKostka.TableauExchange
public import SymmetricFunctions.Core.Macdonald

/-!
# Transposing standard fillings

The reading positions are permuted by transposition. Pullback by its
inverse sends the standard permutations precisely to the standard
permutations for the conjugate shape.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- Swap the two coordinates using the actual diagram of the conjugate. -/
noncomputable def transposeCell (lam : Nat.Partition n) : Cell lam ≃ Cell lam.conjugate where
  toFun u := ⟨u.val.swap, by
    change u.val.swap ∈ ofPartition lam.conjugate
    rw [partitionDiagram_conjugate, mem_transpose, Prod.swap_swap]
    exact u.property⟩
  invFun u := ⟨u.val.swap, by
    change u.val.swap ∈ ofPartition lam
    rw [← mem_transpose, ← partitionDiagram_conjugate]
    exact u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The reindexing of reading positions. -/
noncomputable def transposePosition (lam : Nat.Partition n) : Equiv.Perm (Fin n) :=
  ((reading lam).trans (transposeCell lam)).trans (reading lam.conjugate).symm

/-- The new row and column are the original column and row. -/
theorem transposePosition_spec (lam : Nat.Partition n) (a : Fin n) :
    rowAt lam.conjugate (transposePosition lam a) = colAt lam a ∧
    colAt lam.conjugate (transposePosition lam a) = rowAt lam a := by
  simp only [rowAt, colAt, transposePosition, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

/-- Reindex an arbitrary permutation of the labels. -/
noncomputable def transposeWord (lam : Nat.Partition n) : Equiv.Perm (StandardWord n) where
  toFun T := (transposePosition lam).symm.trans T
  invFun T := (transposePosition lam).trans T
  left_inv T := Equiv.ext fun a => congrArg T ((transposePosition lam).symm_apply_apply a)
  right_inv T := Equiv.ext fun a => congrArg T ((transposePosition lam).apply_symm_apply a)

/-- The label follows its box. -/
theorem transposeWord_apply (lam : Nat.Partition n) (T : StandardWord n) (a : Fin n) :
    transposeWord lam T (transposePosition lam a) = T a :=
  congrArg T ((transposePosition lam).symm_apply_apply a)

/-- Row and column strictness exchange roles under this permutation. -/
theorem transposeWord_standard (lam : Nat.Partition n) (T : StandardWord n) :
    TableauStandard lam T ↔ TableauStandard lam.conjugate (transposeWord lam T) := by
  constructor
  · intro h
    constructor <;> intro i j hr hc <;>
      obtain ⟨a,rfl⟩ := (transposePosition lam).surjective i <;>
      obtain ⟨b,rfl⟩ := (transposePosition lam).surjective j <;>
      rw [(transposePosition_spec lam a).1, (transposePosition_spec lam b).1] at hr <;>
      rw [(transposePosition_spec lam a).2, (transposePosition_spec lam b).2] at hc <;>
      rw [transposeWord_apply, transposeWord_apply]
    · exact h.2 hc hr
    · exact h.1 hc hr
  · intro h
    constructor <;> intro a b hr hc <;>
      rw [← transposeWord_apply lam T a, ← transposeWord_apply lam T b]
    · exact h.2 (by rwa [(transposePosition_spec lam a).1, (transposePosition_spec lam b).1])
        (by rwa [(transposePosition_spec lam a).2, (transposePosition_spec lam b).2])
    · exact h.1 (by rwa [(transposePosition_spec lam a).1, (transposePosition_spec lam b).1])
        (by rwa [(transposePosition_spec lam a).2, (transposePosition_spec lam b).2])

/-- The bijection on the two actual sets of standard tableaux. -/
noncomputable def transposeSYT (lam : Nat.Partition n) : SYT lam ≃ SYT lam.conjugate :=
  (transposeWord lam).subtypeEquiv (transposeWord_standard lam)

end LeanSF.QtKostka
