module

public import Papers.QtKostka.SemistandardCount

/-!
# Diagonal operators of the tableau representation

Multiplication by the content value of a given label is defined
independently of the Hecke action. The least label always occupies
the cell at the origin, providing the base of the Murphy recursion.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- The least label occurs in the first box of the bottom row. -/
theorem tableau_origin (x : SYT lam) {a : Fin n} (ha : a.val = 0) :
    rowAt lam (x.val.symm a) = 0 ∧ colAt lam (x.val.symm a) = 0 := by
  obtain ⟨b,hr,hc⟩ := tableau_position (lam := lam) (b := x.val.symm a)
    (Nat.zero_le _) (Nat.zero_le _)
  have h₀ := x.property.mono (a := b) (b := x.val.symm a)
    (hr.trans_le (Nat.zero_le _)) (hc.trans_le (Nat.zero_le _))
  have he : b = x.val.symm a := by
    apply x.val.injective
    rw [Equiv.apply_symm_apply] at h₀ ⊢
    omega
  exact he ▸ And.intro hr hc

/-- The first content value is the common scalar t^n. -/
theorem tableauValue_first (x : SYT lam) {a : Fin n} (ha : a.val = 0) :
    tableauValue lam x.val a = tau n ^ n := by
  obtain ⟨hr,hc⟩ := tableau_origin x ha
  rw [tableauValue_apply, contentIndex, hr, hc, Nat.add_zero, Nat.sub_zero]

/-- Diagonal multiplication by the content power of the cell carrying a. -/
noncomputable def tableauDiagonal (lam : Nat.Partition n) (a : Fin n) :
    Module.End (ColorField n) (TableauSpace lam) where
  toFun f x := tableauValue lam x.val a * f x
  map_add' f g := by
    funext x
    exact mul_add _ _ _
  map_smul' c f := by
    funext x
    exact mul_left_comm _ _ _

/-- Coordinate formula for diagonal multiplication. -/
theorem tableauDiagonal_apply (a : Fin n) (f : TableauSpace lam) (x : SYT lam) :
    tableauDiagonal lam a f x = tableauValue lam x.val a * f x := rfl

/-- The same coordinate formula holds for the extension by zero. -/
theorem extendTableau_diagonal (a : Fin n) (f : TableauSpace lam) (T : StandardWord n) :
    extendTableau lam (tableauDiagonal lam a f) T =
      tableauValue lam T a * extendTableau lam f T := by
  by_cases h : TableauStandard lam T
  · exact (extendTableau_on (tableauDiagonal lam a f) ⟨T,h⟩).trans
      (congrArg (tableauValue lam T a * ·) (extendTableau_on f ⟨T,h⟩).symm)
  rw [extendTableau_off _ h, extendTableau_off f h, mul_zero]

end LeanSF.QtKostka
