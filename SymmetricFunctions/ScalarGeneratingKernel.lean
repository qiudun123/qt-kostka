module

public import SymmetricFunctions.PowerSeriesFiniteKernel
public import SymmetricFunctions.PowerSeriesPartialFractions

/-! Finite kernels at actual coefficient scalars, with factor transport and genuine one-variable shifts. -/

@[expose] public section

namespace LeanSF.FiniteKernel

variable {A B ι : Type*} [CommRing A] [CommRing B]

noncomputable def scalarKernel (F : PowerSeries A) (s : Finset ι) (u : ι → A) : PowerSeries A :=
  ∏ j ∈ s, PowerSeries.rescale (u j) F

theorem scalarKernel_map (φ : A →+* B) (F : PowerSeries A) (s : Finset ι) (u : ι → A) :
    PowerSeries.map φ (scalarKernel F s u) = scalarKernel (PowerSeries.map φ F) s (fun j => φ (u j)) := by
  simp only [scalarKernel, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact (PowerSeries.rescale_map φ (u j) F).symm

theorem scalarKernel_erase [DecidableEq ι] (F : PowerSeries A) (s : Finset ι) (u : ι → A)
    (i : ι) (hi : i ∈ s) :
    scalarKernel F s u = PowerSeries.rescale (u i) F * scalarKernel F (s.erase i) u :=
  (Finset.mul_prod_erase s (fun j => PowerSeries.rescale (u j) F) hi).symm

theorem scalarKernel_update [DecidableEq ι] (F : PowerSeries A) (s : Finset ι) (u : ι → A)
    (i : ι) (v : A) (hi : i ∈ s) :
    scalarKernel F s (Function.update u i v) = PowerSeries.rescale v F * scalarKernel F (s.erase i) u := by
  rw [scalarKernel_erase F s (Function.update u i v) i hi, Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem scalarKernel_shift [DecidableEq ι] (F E : PowerSeries A) (a : A)
    (h : F * E = PowerSeries.rescale a E) (s : Finset ι) (u : ι → A) (i : ι) (hi : i ∈ s) :
    PowerSeries.rescale (u i) F * scalarKernel E s u =
      scalarKernel E s (Function.update u i (a * u i)) := by
  rw [scalarKernel_erase E s u i hi, scalarKernel_update E s u i (a * u i) hi]
  rw [← mul_assoc, ← map_mul, h, PowerSeries.rescale_rescale]

theorem scalarKernel_factors (F G : PowerSeries A) (a b : A)
    (h : (1 - PowerSeries.C a * PowerSeries.X) * F = (1 - PowerSeries.C b * PowerSeries.X) * G)
    (s : Finset ι) (u : ι → A) :
    geometricFactors s (fun j => a * u j) * scalarKernel F s u =
      geometricFactors s (fun j => b * u j) * scalarKernel G s u := by
  apply PowerSeriesFactor.finite_linear_factors s
  intro j _
  simpa only [RingHom.id_apply, PowerSeries.map_id, id_eq, mul_comm] using
    PowerSeriesFactor.map_rescale_linear_factor (RingHom.id A) (u j) F G a b h

theorem geometricFactors_cancel (s : Finset ι) (u : ι → A) (b : A) (F G : PowerSeries A)
    (h : geometricFactors s u * F = geometricFactors s (fun j => b * u j) * G) :
    F = geometricRatio s u b * G := by
  calc
    F = (geometricFactors s u * geometricProductInverse s u) * F := by
      rw [geometricFactors_mul_inverse, one_mul]
    _ = geometricProductInverse s u * (geometricFactors s u * F) := by ring
    _ = geometricProductInverse s u * (geometricFactors s (fun j => b * u j) * G) := by rw [h]
    _ = geometricRatio s u b * G := by rw [geometricRatio]; ring

end LeanSF.FiniteKernel
