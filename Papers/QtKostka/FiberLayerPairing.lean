module

public import Papers.QtKostka.QuotientPairing

/-!
# Perfect pairing on the two graded pieces

We identify G at the complementary degree modulo its preceding space
with the full linear dual of F modulo its preceding space. The value on
classes is the original dot product on standard fillings in the fiber.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace Module

variable {n : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)} {d s : ℤ}

/-- The image of the kernel inside the ambient space is the earlier filtered piece. -/
theorem layerProjection_ker_image {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {P Q : Submodule K V} (h : Q ≤ P) :
    (LinearMap.ker (layerProjection P Q)).map P.subtype = Q := by
  ext v
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (layerProjection_eq_zero u).mp (LinearMap.mem_ker.mp hu)
  · intro hv
    exact ⟨⟨v, h hv⟩, LinearMap.mem_ker.mpr ((layerProjection_eq_zero _).mpr hv), rfl⟩

/-- The two annihilator equalities needed on the original filling space. -/
theorem fiberLayer_annihilators (μ : Nat.Partition n) (D : Finset (Fin n))
    (hs : s = (n.choose 2 : ℤ) - d) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    lastSpace μ s D = orthogonal ((LinearMap.ker
        (layerProjection (firstSpace μ d D) (firstSpace μ (d-1) D))).map (firstSpace μ d D).subtype) ∧
      lastSpace μ (s-1) D = orthogonal (LinearMap.range (firstSpace μ d D).subtype) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  rw [layerProjection_ker_image (firstSpace_mono μ D (show d-1 ≤ d by omega)),
    Submodule.range_subtype, firstSpace_dual, firstSpace_dual,
    show (n.choose 2 : ℤ) - (d-1) - 1 = s by omega, ← hs]
  exact ⟨rfl, rfl⟩

/-- The perfect duality of the two actual subquotients. -/
noncomputable def fiberLayerPairing (μ : Nat.Partition n) (D : Finset (Fin n))
    (hs : s = (n.choose 2 : ℤ) - d) :
    LastLayer μ D s ≃ₗ[ColorField n] Dual (ColorField n) (FirstLayer μ D d) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact quotientDualEquiv (Submodule.subtype_injective _) (layerProjection_surjective _ _)
    (fiberLayer_annihilators μ D hs).1 (fiberLayer_annihilators μ D hs).2

/-- The pairing on classes is computed on any representatives. -/
theorem fiberLayerPairing_apply (hs : s = (n.choose 2 : ℤ) - d)
    (g : lastSpace μ s D) (f : firstSpace μ d D) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    fiberLayerPairing μ D hs (layerProjection _ (lastSpace μ (s-1) D) g)
      (layerProjection _ (firstSpace μ (d-1) D) f) = pairing (ColorField n) _ f.val g.val := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact quotientDualEquiv_apply (Submodule.subtype_injective _) (layerProjection_surjective _ _)
    (fiberLayer_annihilators μ D hs).1 (fiberLayer_annihilators μ D hs).2 g f

end LeanSF.QtKostka
