module

public import Papers.QtKostka.TableauDiagonal

/-!
# The Murphy recursion on standard tableaux

First move a diagonal operator through a single generator. The
quadratic identity then cancels the lower term exactly.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- The two-coordinate commutation formula. -/
theorem exchange_diagonal {K : Type*} [Field K] (t : K) {x y : K} (h : x ≠ y)
    (a b : K) :
    exchange t x y (x * a) (y * b) = y * (exchange t x y a b - (t-1) * a) := by
  have hy := sub_ne_zero.mpr h.symm
  unfold exchange moveWeight stay
  field_simp
  ring

/-- Moving multiplication by the smaller label's value through an exchange. -/
theorem tableauOperator_diagonal (i : Fin (n-1)) (f : TableauSpace lam) (x : SYT lam) :
    tableauOperator lam i (tableauDiagonal lam (smallLetter i) f) x =
      tableauValue lam x.val (largeLetter i) *
        (tableauOperator lam i f x - (tau n - 1) * f x) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  rw [tableauOperator_apply, tableauOperator_apply, tableauDiagonal_apply, extendTableau_diagonal,
    tableauValue_adjacent, positionSwap, Equiv.swap_apply_left]
  exact exchange_diagonal (tau n) (x.property.adjacent_ne i) _ _

/-- The product of two exchanges around the smaller diagonal is t times the larger one. -/
theorem tableauOperator_sandwich (lam : Nat.Partition n) (i : Fin (n-1)) :
    tableauOperator lam i * tableauDiagonal lam (smallLetter i) * tableauOperator lam i =
      tau n • tableauDiagonal lam (largeLetter i) := by
  apply LinearMap.ext
  intro f
  funext x
  have he := congrFun (DFunLike.congr_fun ((tableauOperator_relations lam).1 i) f) x
  change tableauOperator lam i (tableauOperator lam i f) x =
    (tau n - 1) * tableauOperator lam i f x + tau n * f x at he
  change tableauOperator lam i (tableauDiagonal lam (smallLetter i) (tableauOperator lam i f)) x =
    tau n * tableauDiagonal lam (largeLetter i) f x
  rw [tableauOperator_diagonal, he, add_sub_cancel_left, tableauDiagonal_apply, mul_left_comm]

end LeanSF.QtKostka
