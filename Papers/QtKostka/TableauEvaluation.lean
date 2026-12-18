module

public import Papers.QtKostka.MatrixDecomposition

/-!
# Intertwiners from one tableau representation

Evaluation at the distinguished delta vector identifies the Hom
space with the diagonal corner. The inverse is built from matrix
units and intertwines the action of the full algebra.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}
    {V : Type*} [AddCommGroup V] [Module (ColorField n) V]
    {ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V}

/-- Interpolating a linear map from the images of the standard delta vectors. -/
noncomputable def tableauFromVector (v : multiplicitySpace ρ lam) :
    TableauSpace lam →ₗ[ColorField n] V where
  toFun f := ∑ x : SYT lam, f x • multiplicityPut ρ x v
  map_add' f g := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul, smul_eq_mul]

/-- Images of the individual delta vectors. -/
theorem tableauFromVector_delta (v : multiplicitySpace ρ lam) (x : SYT lam) :
    tableauFromVector v (tableauDelta x) = multiplicityPut ρ x v := by
  change ∑ y, tableauDelta x y • multiplicityPut ρ y v = _
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · rw [tableauDelta, ite_eq_left rfl, one_smul]
  · exact fun y _ hy => by rw [tableauDelta, ite_eq_right hy, zero_smul]

/-- Intertwining is an immediate consequence of the matrix column identity. -/
theorem tableauFromVector_mem (v : multiplicitySpace ρ lam) :
    tableauFromVector v ∈ heckeHom (tableauAction lam) ρ := by
  apply mem_heckeHom.mpr
  intro p f
  have he (x : SYT lam) : tableauFromVector v (tableauAction lam p (tableauDelta x)) =
      ρ p (tableauFromVector v (tableauDelta x)) := by
    rw [tableauFromVector_delta, multiplicityPut_action]
    rfl
  rw [← tableauDelta_sum f]
  simp only [map_sum, map_smul, he]

/-- Evaluation of an intertwiner lies in the diagonal corner. -/
theorem tableauEvaluation_mem (F : heckeHom (tableauAction lam) ρ) :
    F.val (tableauDelta (baseTableau lam)) ∈ multiplicitySpace ρ lam := by
  apply LinearMap.mem_range.mpr
  refine ⟨F.val (tableauDelta (baseTableau lam)),?_⟩
  rw [← mem_heckeHom.mp F.property, tableauUnit_delta]

/-- Evaluation at one tableau identifies the full intertwiner space with the corner. -/
noncomputable def tableauEvaluation
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V)
    (lam : Nat.Partition n) :
    heckeHom (tableauAction lam) ρ ≃ₗ[ColorField n] multiplicitySpace ρ lam where
  toFun F := ⟨_,tableauEvaluation_mem F⟩
  invFun v := ⟨tableauFromVector v,tableauFromVector_mem v⟩
  left_inv F := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    let v : multiplicitySpace ρ lam := ⟨_,tableauEvaluation_mem F⟩
    change tableauFromVector v f = F.val f
    have he (x : SYT lam) : tableauFromVector v (tableauDelta x) = F.val (tableauDelta x) := by
      rw [tableauFromVector_delta, multiplicityPut_apply]
      change ρ _ (F.val (tableauDelta (baseTableau lam))) = _
      rw [← mem_heckeHom.mp F.property, tableauUnit_delta]
    rw [← tableauDelta_sum f]
    simp only [map_sum, map_smul, he]
  right_inv v := by
    apply Subtype.ext
    change tableauFromVector v (tableauDelta (baseTableau lam)) = v.val
    rw [tableauFromVector_delta, multiplicityPut_apply, multiplicitySpace_fixed]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The dimension of the Hom space from a tableau representation is its multiplicity. -/
theorem finrank_tableauEvaluation
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V)
    (lam : Nat.Partition n) :
    Module.finrank (ColorField n) (heckeHom (tableauAction lam) ρ) = tableauMultiplicity ρ lam :=
  (tableauEvaluation ρ lam).finrank_eq

end LeanSF.QtKostka
