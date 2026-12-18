module

public import Papers.QtKostka.TransposeSwitch
public import Papers.QtKostka.SignDual

/-!
# Duality of conjugate tableaux

Transpose induces a perfect pairing on the two tableau modules. The
adjoint identity uses separation only at standard tableaux. It then
uses characteristic two to cancel the moving terms.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace Module
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- The two generator contributions add up to the scalar part of the relation. -/
theorem tableauOperator_adjoint (i : Fin (n-1)) (f : TableauSpace lam)
    (w : TableauSpace lam.conjugate) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    pairing (ColorField n) _ (tableauOperator lam i f) (transposeFunction lam w) +
      pairing (ColorField n) _ f (transposeFunction lam (tableauOperator lam.conjugate i w)) =
      (tau n - 1) * pairing (ColorField n) _ f (transposeFunction lam w) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : CharP (ColorField n) 2 := colorField_charP n
  dsimp only
  simp only [pairing_apply, tableauOperator_apply, transposeOperator_apply,
    exchange, add_mul, mul_add, Finset.sum_add_distrib]
  rw [tableau_sum_switched, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [stay_reverse (tau n) (x.property.adjacent_ne i)]
  ring

/-- The perfect pairing obtained by matching each tableau with its transpose. -/
noncomputable def tableauDuality (lam : Nat.Partition n) :
    TableauSpace lam.conjugate ≃ₗ[ColorField n] Dual (ColorField n) (TableauSpace lam) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact (transposeFunction lam).trans
    ((pairing (ColorField n) (SYT lam)).toDual (pairing_nondegenerate _ _))

/-- An evaluation formula with the untransposed input on the left. -/
theorem tableauDuality_apply (w : TableauSpace lam.conjugate) (v : TableauSpace lam) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    tableauDuality lam w v = pairing (ColorField n) _ v (transposeFunction lam w) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact (pairing_isSymm (ColorField n) (SYT lam)).eq _ _

/-- The pairing takes the adjoint of each sign relation to a fixed-vector test. -/
theorem tableau_signAdjoint (lam : Nat.Partition n) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    SignAdjoint (tableauDuality lam) (tau n) (tableauOperator lam)
      (tableauOperator lam.conjugate) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  intro i w v
  rw [map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  simp only [tableauDuality_apply]
  apply eq_sub_iff_add_eq.mpr
  rw [add_right_comm, tableauOperator_adjoint, sub_mul, one_mul, sub_add_cancel]

end LeanSF.QtKostka
