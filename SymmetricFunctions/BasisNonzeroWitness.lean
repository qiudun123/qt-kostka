module

public import Mathlib.LinearAlgebra.Basis.Defs

/-! A nonzero linear functional gives a genuine nonzero source basis value whenever its target basis values are scalar images. -/

@[expose] public section

namespace LeanSF

theorem exists_basis_witness_of_scalar_map {R S W ι : Type*}
    [CommSemiring R] [CommSemiring S] [AddCommMonoid W] [Module S W]
    (φ : R →+* S) (b : Module.Basis ι S W) (L : W →ₗ[S] S) (a : ι → R)
    (h : ∀ i, φ (a i) = L (b i)) (w : W) (hw : L w ≠ 0) : ∃ i, a i ≠ 0 := by
  classical
  by_contra hn
  have ha (i : ι) : a i = 0 := Classical.byContradiction (fun hi => hn ⟨i, hi⟩)
  have hL : L = 0 := by
    apply b.ext
    intro i
    simpa only [ha i, map_zero, LinearMap.zero_apply] using (h i).symm
  exact hw (by rw [hL, LinearMap.zero_apply])

end LeanSF
