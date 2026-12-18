module

public import Papers.QtKostka.IncreasingBlocks

/-!
# The intermediate quotient by strict swap differences

The quotient still has one basis vector for each blockwise sorted word.
The repeated-letter relations are imposed only at the next stage.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The nonsorted words index a linearly independent spanning family for R. -/
theorem differenceFamily_basis (hβ : IsWeakComposition n β)
    (B : Module.Basis (ContentWords n α) K V) :
    let f := fun w : {w : ContentWords n α // w ≠ blockSort β w} =>
      B w.val - B (blockSort β w.val)
    LinearIndependent K f ∧ Submodule.span K (Set.range f) = stepDifferences β B := by
  intro f
  constructor
  · have he : f = (differenceBasis hβ B) ∘ Subtype.val := by
      funext w
      change B w.val - B (blockSort β w.val) = differenceBasis hβ B w.val
      rw [differenceBasis_apply, ite_eq_right w.property]
    rw [he]
    exact (differenceBasis hβ B).linearIndependent.comp _ Subtype.val_injective
  · rw [stepDifferences_eq_sorted hβ, sortedDifferences]
    congr 1
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨w.val,w.property,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨⟨w,hw⟩,rfl⟩

/-- The classes of the blockwise sorted words form a basis of the first quotient. -/
theorem sortedQuotient_basis (hβ : IsWeakComposition n β)
    (B : Module.Basis (ContentWords n α) K V) :
    ∃ b : Module.Basis {w : ContentWords n α // w = blockSort β w} K
        (V ⧸ stepDifferences β B), ∀ w, b w = (stepDifferences β B).mkQ (B w.val) := by
  let I := {w : ContentWords n α // w = blockSort β w}
  let s : ContentWords n α → I := fun w => ⟨blockSort β w,(blockSort_twice hβ w).symm⟩
  let C : Module.Basis I K (I → K) := Pi.basisFun K _
  let R := stepDifferences β B
  let p : V →ₗ[K] (I → K) := B.constr K fun w => C (s w)
  have hp (w) : p (B w) = C (s w) := by simp only [p, Module.Basis.constr_basis]
  have hk : R ≤ LinearMap.ker p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,i,hi,_,rfl⟩
    have hs : s (wordStep i w) = s w := Subtype.ext (blockSort_step hβ hi w)
    apply LinearMap.mem_ker.mpr
    rw [map_sub, hp, hp, hs, sub_self]
  let P := R.liftQ p hk
  have ht (w) : P (R.mkQ (B w)) = C (s w) := by
    simp only [P, Submodule.mkQ_apply, Submodule.liftQ_apply, hp]
  let L : (I → K) →ₗ[K] (V ⧸ R) := C.constr K fun w => R.mkQ (B w.val)
  have hl (w) : L (C w) = R.mkQ (B w.val) := by simp only [L, Module.Basis.constr_basis]
  have hpl : P.comp L = LinearMap.id := by
    apply C.ext
    intro w
    have hs : s w.val = w := Subtype.ext w.property.symm
    rw [LinearMap.comp_apply, hl, ht, hs, LinearMap.id_apply]
  have hlp : L.comp P = LinearMap.id := by
    have he : (L.comp P).comp R.mkQ = R.mkQ := by
      apply B.ext
      intro w
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ht, hl]
      exact ((Submodule.Quotient.eq R).mpr (sortedDifference_mem hβ B w)).symm
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := R.mkQ_surjective v
    exact DFunLike.congr_fun he x
  refine ⟨C.map (LinearEquiv.ofLinearMap L P hlp hpl), ?_⟩
  intro w
  rw [Module.Basis.map_apply]
  exact hl w

end LeanSF.QtKostka
