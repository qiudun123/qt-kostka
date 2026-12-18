module

public import Papers.QtKostka.SignDual
public import Papers.QtKostka.FiberLayerPairing
public import Papers.QtKostka.WordLayerPairing
public import Papers.QtKostka.OutputSpace

/-!
# Sign classes and the fixed part of G

Adjointness on the original fiber descends to the two filtration
quotients. In particular, the annihilator of the internal images is
exactly the simultaneous eigenspace, without a splitting hypothesis.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace Module

variable {n l : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)} {d s : ℤ}

/-- The generators on the graded space of the opposite filtration. -/
noncomputable abbrev lastGraded (μ : Nat.Partition n) (D : Finset (Fin n)) (s : ℤ) :=
  layerGenerators (lastSpace_stable μ D s) (lastSpace_stable μ D (s-1))

/-- The adjoint of a generator plus one on classes. -/
theorem fiberLayer_signAdjoint (μ : Nat.Partition n) (D : Finset (Fin n))
    (hs : s = (n.choose 2 : ℤ) - d) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    SignAdjoint (fiberLayerPairing μ D hs) (tau n) (firstGraded μ D d) (lastGraded μ D s) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  intro i w v
  obtain ⟨g, rfl⟩ := layerProjection_surjective (lastSpace μ s D) (lastSpace μ (s-1) D) w
  obtain ⟨f, rfl⟩ := layerProjection_surjective (firstSpace μ d D) (firstSpace μ (d-1) D) v
  rw [map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  unfold firstGraded lastGraded
  rw [layerGenerators_apply, layerGenerators_apply]
  simp only [fiberLayerPairing_apply hs, restrictedGenerators_apply]
  apply eq_sub_iff_add_eq.mpr
  rw [add_right_comm, fiberOperator_adjoint, sub_mul, one_mul, sub_add_cancel]

/-- The quotient on the F side is dual to the fixed space on the G side. -/
noncomputable def signLayerDual (μ : Nat.Partition n) (D : Finset (Fin n))
    (β : Fin l → ℕ) (hs : s = (n.choose 2 : ℤ) - d) :
    fixedSpace β (tau n) (lastGraded μ D s) ≃ₗ[ColorField n]
      Dual (ColorField n) (SignQuotient β (firstGraded μ D d)) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact signDualEquiv (fiberLayer_signAdjoint μ D hs) β

/-- The fixed classes in G with their canonical representatives. -/
noncomputable abbrev lastFixedProjection (μ : Nat.Partition n) (D : Finset (Fin n)) (s : ℤ)
    (β : Fin l → ℕ) : invariantLast μ s D β →ₗ[ColorField n] fixedSpace β (tau n) (lastGraded μ D s) :=
  fixedLayerProjection β (tau n) (lastSpace_stable μ D s) (lastSpace_stable μ D (s-1))

/-- Existence of a fixed representative on the G side. -/
theorem lastFixedProjection_surjective (μ : Nat.Partition n) (D : Finset (Fin n))
    (s : ℤ) (β : Fin l → ℕ) : Function.Surjective (lastFixedProjection μ D s β) :=
  fixedLayerProjection_surjective β (fiberOperator_relations μ D true) _ _

/-- Formula for the pairing on the sign quotient using fixed representatives. -/
theorem signLayerDual_apply {β : Fin l → ℕ} (hs : s = (n.choose 2 : ℤ) - d)
    (g : invariantLast μ s D β) (f : firstSpace μ d D) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    signLayerDual μ D β hs (lastFixedProjection μ D s β g)
      ((signRelations β (firstGraded μ D d)).mkQ (layerProjection _ (firstSpace μ (d-1) D) f)) =
      pairing (ColorField n) _ f.val g.val := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact fiberLayerPairing_apply hs
    (⟨g.val, (mem_blockInvariants.mp g.property).1⟩ : lastSpace μ s D) f

end LeanSF.QtKostka
