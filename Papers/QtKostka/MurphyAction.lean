module

public import Papers.QtKostka.MurphyElements

/-!
# Murphy elements act by tableau contents

The elements of the same presented algebra act with the desired
contents simultaneously on all shapes. The proof proceeds only over
the labels that exist, including the empty case.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- The Murphy element at the initial label acts by the constant shifted value. -/
theorem contentElement_first (lam : Nat.Partition n) {a : Fin n} (ha : a.val = 0) :
    tableauAction lam (contentElement n a) = tableauDiagonal lam a := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  change tableauAction lam (murphyElement n (tau n) a.val) = _
  rw [ha, murphyElement_zero, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  apply LinearMap.ext
  intro f
  funext x
  rw [LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, smul_eq_mul,
    tableauDiagonal_apply, tableauValue_first x ha]

/-- The sandwich identity implements one step in every tableau action. -/
theorem contentElement_next (lam : Nat.Partition n) (i : Fin (n-1))
    (h : tableauAction lam (contentElement n (smallLetter i)) =
      tableauDiagonal lam (smallLetter i)) :
    tableauAction lam (contentElement n (largeLetter i)) =
      tableauDiagonal lam (largeLetter i) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have ht := (tau_isPrimitiveRoot n).ne_zero (by have := twice_lt_colorModulus n; omega)
  rw [contentElement_step, map_smul, map_mul, map_mul, tableauAction_generator, h,
    tableauOperator_sandwich, inv_smul_smul₀ ht]

/-- The multiplicative elements realize the full diagonal sequence for each tableau. -/
theorem contentElement_action (lam : Nat.Partition n) (a : Fin n) :
    tableauAction lam (contentElement n a) = tableauDiagonal lam a := by
  obtain ⟨j,hj⟩ := a
  induction j with
  | zero => exact contentElement_first lam rfl
  | succ j ih =>
    let i : Fin (n-1) := ⟨j,by omega⟩
    exact contentElement_next lam i (ih (Nat.lt_of_succ_lt hj))

/-- Simultaneous evaluation at every tableau of every shape. -/
theorem contentElement_apply (a : Fin n) (f : TableauSpace lam) (x : SYT lam) :
    tableauAction lam (contentElement n a) f x = tableauValue lam x.val a * f x := by
  rw [contentElement_action, tableauDiagonal_apply]

end LeanSF.QtKostka
