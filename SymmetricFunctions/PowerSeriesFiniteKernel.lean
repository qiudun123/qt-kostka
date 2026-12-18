module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.MvPolynomial.Eval

/-! Finite generating kernels with actual independent polynomial variables. -/

@[expose] public section

namespace LeanSF.PowerSeriesFactor

variable {A B ι : Type*} [CommRing A] [CommRing B]

theorem map_rescale_linear_factor (φ : A →+* B) (u : B) (F G : PowerSeries A) (a b : A)
    (h : (1 - PowerSeries.C a * PowerSeries.X) * F = (1 - PowerSeries.C b * PowerSeries.X) * G) :
    (1 - PowerSeries.C (u * φ a) * PowerSeries.X) * PowerSeries.rescale u (PowerSeries.map φ F) =
      (1 - PowerSeries.C (u * φ b) * PowerSeries.X) * PowerSeries.rescale u (PowerSeries.map φ G) := by
  have h' := congrArg (fun H => PowerSeries.rescale u (PowerSeries.map φ H)) h
  have hC (c : B) : PowerSeries.rescale u (PowerSeries.C c) = PowerSeries.C c := by
    ext n
    by_cases hn : n = 0 <;> simp [PowerSeries.coeff_C, hn]
  convert h' using 1 <;>
    simp only [map_mul, map_sub, map_one, PowerSeries.map_C, PowerSeries.map_X,
      PowerSeries.rescale_X, hC] <;> ring

theorem finite_linear_factors (s : Finset ι) (F G : ι → PowerSeries A) (a b : ι → A)
    (h : ∀ j ∈ s, (1 - PowerSeries.C (a j) * PowerSeries.X) * F j =
      (1 - PowerSeries.C (b j) * PowerSeries.X) * G j) :
    (∏ j ∈ s, (1 - PowerSeries.C (a j) * PowerSeries.X)) * (∏ j ∈ s, F j) =
      (∏ j ∈ s, (1 - PowerSeries.C (b j) * PowerSeries.X)) * (∏ j ∈ s, G j) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl h

noncomputable def finiteKernel (F : PowerSeries A) (s : Finset ι) :
    PowerSeries (MvPolynomial ι A) :=
  ∏ j ∈ s, PowerSeries.rescale (MvPolynomial.X j) (PowerSeries.map MvPolynomial.C F)

theorem finiteKernel_empty (F : PowerSeries A) : finiteKernel F (∅ : Finset ι) = 1 := by
  simp [finiteKernel]

theorem finiteKernel_mul (F G : PowerSeries A) (s : Finset ι) :
    finiteKernel (F * G) s = finiteKernel F s * finiteKernel G s := by
  simp only [finiteKernel, map_mul, Finset.prod_mul_distrib]

theorem finiteKernel_rescale (F : PowerSeries A) (a : A) (s : Finset ι) :
    finiteKernel (PowerSeries.rescale a F) s =
      PowerSeries.rescale (MvPolynomial.C a) (finiteKernel F s) := by
  simp only [finiteKernel, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  ext n
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_map, map_mul, map_pow]
  ac_rfl

noncomputable def linearFactors (a : A) (s : Finset ι) : PowerSeries (MvPolynomial ι A) :=
  ∏ j ∈ s, (1 - PowerSeries.C (MvPolynomial.X j * MvPolynomial.C a) * PowerSeries.X)

@[simp] theorem constantCoeff_linearFactors (a : A) (s : Finset ι) :
    PowerSeries.constantCoeff (linearFactors a s) = 1 := by
  simp [linearFactors]

theorem isUnit_linearFactors (a : A) (s : Finset ι) : IsUnit (linearFactors a s) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_linearFactors]
  exact isUnit_one

theorem finiteKernel_map (φ : A →+* B) (F : PowerSeries A) (s : Finset ι) :
    PowerSeries.map (MvPolynomial.map φ) (finiteKernel F s) = finiteKernel (PowerSeries.map φ F) s := by
  simp only [finiteKernel, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  ext n
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_rescale, map_mul, map_pow,
    MvPolynomial.map_X, MvPolynomial.map_C]

theorem finiteKernel_linear_factors (F G : PowerSeries A) (a b : A) (s : Finset ι)
    (h : (1 - PowerSeries.C a * PowerSeries.X) * F = (1 - PowerSeries.C b * PowerSeries.X) * G) :
    (∏ j ∈ s, (1 - PowerSeries.C (MvPolynomial.X j * MvPolynomial.C a) * PowerSeries.X)) *
        finiteKernel F s =
      (∏ j ∈ s, (1 - PowerSeries.C (MvPolynomial.X j * MvPolynomial.C b) * PowerSeries.X)) *
        finiteKernel G s := by
  apply finite_linear_factors s
  intro j _
  exact map_rescale_linear_factor MvPolynomial.C (MvPolynomial.X j) F G a b h

end LeanSF.PowerSeriesFactor
