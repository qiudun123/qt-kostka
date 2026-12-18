module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Actual coordinate projections, with finite identity resolution and exact action of linear functionals. -/

@[expose] public section

namespace LeanSF

variable {ι R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

noncomputable def basisCoordinateProjection (b : Module.Basis ι R M) (i : ι) : M →ₗ[R] M :=
  (b.coord i).smulRight (b i)

@[simp] theorem basisCoordinateProjection_apply (b : Module.Basis ι R M) (i : ι) (v : M) :
    basisCoordinateProjection b i v = b.repr v i • b i := rfl

theorem basisCoordinateProjection_basis [DecidableEq ι] (b : Module.Basis ι R M) (i j : ι) :
    basisCoordinateProjection b i (b j) = if j = i then b i else 0 := by
  rw [basisCoordinateProjection_apply, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs with h
  · exact one_smul _ _
  · exact zero_smul _ _

theorem basisCoordinateProjection_idempotent (b : Module.Basis ι R M) (i : ι) :
    (basisCoordinateProjection b i).comp (basisCoordinateProjection b i) = basisCoordinateProjection b i := by
  classical
  apply LinearMap.ext
  intro v
  simp [basisCoordinateProjection_apply]

theorem basisCoordinateProjection_comp_eq_zero (b : Module.Basis ι R M) (i j : ι) (hij : i ≠ j) :
    (basisCoordinateProjection b i).comp (basisCoordinateProjection b j) = 0 := by
  classical
  apply LinearMap.ext
  intro v
  simp [basisCoordinateProjection_apply, hij]

theorem sum_basisCoordinateProjection [Fintype ι] (b : Module.Basis ι R M) :
    (∑ i : ι, basisCoordinateProjection b i) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.sum_apply, basisCoordinateProjection_apply, LinearMap.id_apply]
  exact b.sum_repr v

theorem linearFunctional_basisCoordinateProjection (b : Module.Basis ι R M) (i : ι)
    (L : M →ₗ[R] R) (v : M) : L (basisCoordinateProjection b i v) = b.repr v i * L (b i) := by
  rw [basisCoordinateProjection_apply, map_smul, smul_eq_mul]

theorem linearFunctional_projection_ne_zero_iff (b : Module.Basis ι R M) (i : ι)
    (L : M →ₗ[R] R) : L.comp (basisCoordinateProjection b i) ≠ 0 ↔ L (b i) ≠ 0 := by
  classical
  constructor
  · intro hL hb
    apply hL
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, linearFunctional_basisCoordinateProjection, hb, mul_zero,
      LinearMap.zero_apply]
  · intro hb hL
    have h := LinearMap.congr_fun hL (b i)
    simp only [LinearMap.comp_apply, basisCoordinateProjection_basis, ite_true, LinearMap.zero_apply] at h
    exact hb h

end LeanSF
