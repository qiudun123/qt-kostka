module

public import Papers.QtKostka.TransposePairing
public import Papers.QtKostka.InvariantCopies

/-!
# The sign quotient of a row Specht module

Pull the perfect pairing back through the actual row Specht realization.
The quotient by the sum of the sign relations has dual the parabolic
fixed space of the transposed tableau representation.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke Module
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- The generators acting on the genuine Specht quotient. -/
noncomputable def spechtOperators (lam : Nat.Partition n) (i : Fin (n-1)) :
    Module.End (ColorField n) (SpechtSpace lam) :=
  spechtAction lam (generator n (tau n) i)

/-- The duality with the conjugate tableau representation. -/
noncomputable def spechtDuality (lam : Nat.Partition n) :
    TableauSpace lam.conjugate ≃ₗ[ColorField n] Dual (ColorField n) (SpechtSpace lam) :=
  (tableauDuality lam).trans (spechtTableau lam).dualMap

/-- The adjoint of Tᵢ+1 on the cyclic quotient is the conjugate fixed-space test. -/
theorem specht_signAdjoint (lam : Nat.Partition n) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    SignAdjoint (spechtDuality lam) (tau n) (spechtOperators lam)
      (tableauOperator lam.conjugate) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  intro i w v
  simp only [spechtDuality, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    map_add, spechtOperators, spechtTableau_action, tableauAction_generator]
  simpa only [map_add] using tableau_signAdjoint lam i w (spechtTableau lam v)

/-- The exact dimension for sign blocks of any weak composition. -/
theorem finrank_specht_sign {k : ℕ} {β : Fin k → ℕ} (lam : Nat.Partition n)
    (hβ : IsWeakComposition n β) :
    finrank (ColorField n) (SignQuotient β (spechtOperators lam)) =
      kostkaCount lam.conjugate β := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ := finite_specht lam
  have h := (signDualEquiv (specht_signAdjoint lam) β).finrank_eq
  rw [Subspace.dual_finrank_eq] at h
  rw [← h, ← finrank_tableauInvariants lam.conjugate hβ]
  have he : tableauOperator lam.conjugate =
      fun i => tableauAction lam.conjugate (generator n (tau n) i) :=
    funext fun i => (tableauAction_generator lam.conjugate i).symm
  rw [he]
  rfl

/-- Lemma 5.2 for every pair of partitions, with the indicated two conjugates. -/
def TwoKostka : Prop :=
  ∀ (n : ℕ) (lam ρ : Nat.Partition n),
    finrank (ColorField n) (SignQuotient (partitionRow lam.conjugate) (spechtOperators ρ)) =
      kostkaCount ρ.conjugate (partitionRow lam.conjugate)

/-- The conjugate Kostka number is obtained from the sign quotient of the Specht module. -/
theorem twoKostka : TwoKostka := by
  intro n lam ρ
  exact finrank_specht_sign ρ (rows_total lam.conjugate)

end LeanSF.QtKostka
