module

public import Papers.QtKostka.SignLayerDual

/-!
# Quotients and the adjoint test in Theorem 5.7

Record the invariant quotient and the two equivalences on representatives
before identifying the dual map. The congruence is membership of the
difference in the preceding opposite space.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)} {d s : ℤ}

/-- Quotient of the invariant spaces at consecutive cutoffs, using the actual inclusion. -/
noncomputable def firstInvariantQuotient (μ : Nat.Partition n) (D : Finset (Fin n))
    (α : Fin k → ℕ) (d : ℤ) :
    (invariantFirst μ d D α ⧸ LinearMap.range
      (fixedSubspaceInclusion α (tau n) (fiberOperator μ D false)
        (firstSpace_mono μ D (show d - 1 ≤ d by omega)))) ≃ₗ[ColorField n]
      fixedSpace α (tau n) (firstGraded μ D d) :=
  (Submodule.quotEquivOfEq _ _ (ker_fixedLayerProjection α (tau n)
    (firstSpace_stable μ D d) (firstSpace_stable μ D (d-1))
    (firstSpace_mono μ D (by omega))).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (firstFixedProjection_surjective μ D d α))

/-- The adjoint of the internal relation on actual representatives. -/
theorem fiber_relation_pairing (i : Fin (n-1)) (f g : DescentFiber μ D → ColorField n) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    pairing (ColorField n) _ (fiberOperator μ D false i f + f) g =
      pairing (ColorField n) _ f (tau n • g - fiberOperator μ D true i g) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  rw [map_add,LinearMap.add_apply,map_sub,map_smul,smul_eq_mul]
  apply eq_sub_iff_add_eq.mpr
  rw [add_right_comm,fiberOperator_adjoint,sub_mul,one_mul,sub_add_cancel]

/-- The first equivalence of the displayed orthogonality test. -/
theorem fiber_relation_iff (d : ℤ) (i : Fin (n-1)) (g : DescentFiber μ D → ColorField n) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    (∀ f ∈ firstSpace μ d D,
      pairing (ColorField n) _ (fiberOperator μ D false i f + f) g = 0) ↔
      tau n • g - fiberOperator μ D true i g ∈ orthogonal (firstSpace μ d D) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  simp only [fiber_relation_pairing]
  rfl

/-- The second equivalence, with the same sign as in the congruence. -/
theorem fiber_relation_congruence (hs : s = (n.choose 2 : ℤ) - d) (i : Fin (n-1))
    (g : DescentFiber μ D → ColorField n) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    tau n • g - fiberOperator μ D true i g ∈ orthogonal (firstSpace μ d D) ↔
      fiberOperator μ D true i g - tau n • g ∈ lastSpace μ (s-1) D := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  rw [firstSpace_dual,hs,← neg_sub (fiberOperator μ D true i g),Submodule.neg_mem_iff]

end LeanSF.QtKostka
