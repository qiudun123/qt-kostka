module

public import SymmetricFunctions.ScalarGeneratingKernel
public import SymmetricFunctions.CoordinateLaurentOverFactors
public import SymmetricFunctions.OuterLaurentExtraction
public import SymmetricFunctions.InverseGeometricPartialFractions

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## ScalarCoordinateKernel -/

section

/-! Actual scalar-node elementary kernels and their conjugated Macdonald Laurent ratio. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel

variable (S : Type*) [CommRing S] [Algebra ℚ S] [Algebra RationalFunction S]

noncomputable def scalarElementaryKernel {ι : Type*} (s : Finset ι) (u : ι → S) : PowerSeries (SymmetricFunction S) :=
  scalarKernel (elementarySeries S) s (fun j => MvPolynomial.C (u j))

noncomputable def coordinateModeSeriesOver (i : Fin 2) (k : ℤ) :
    PowerSeries (SymmetricFunction S) →ₗ[S] PowerSeries (SymmetricFunction S) :=
  powerSeriesLinearExtension (parameterCoordinateDOver S i k)

theorem coordinateModeSeriesOver_laurent (i : Fin 2) (k : ℤ) (F : PowerSeries (SymmetricFunction S)) :
    coordinateModeSeriesOver S i k F = laurentCoefficientSeries k
      (PowerSeries.map (parameterCoordinateLaurentOver S i).toRingHom F *
        PowerSeries.C ((PowerSeries.map (parameterCoordinatesOver S i).toAlgHom.toRingHom
          (vertexExteriorSeries S)) : LaurentSeries (SymmetricFunction S))) := by
  apply PowerSeries.ext
  intro n
  rw [coordinateModeSeriesOver, coeff_powerSeriesLinearExtension, coeff_laurentCoefficientSeries,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_map]
  exact parameterCoordinateDOver_laurent S i k (PowerSeries.coeff n F)

theorem scalarElementaryKernel_laurent_ratio {ι : Type*} (i : Fin 2) (s : Finset ι) (u : ι → S) :
    PowerSeries.map (parameterCoordinateLaurentOver S i).toRingHom (scalarElementaryKernel S s u) =
      geometricRatio s (fun j => HahnSeries.single (-1 : ℤ) (MvPolynomial.C (u j)))
        (HahnSeries.C (MvPolynomial.C (algebraMap RationalFunction S (parameter i.rev)))) *
          PowerSeries.map (HahnSeries.C : SymmetricFunction S →+* LaurentSeries (SymmetricFunction S))
            (scalarElementaryKernel S s u) := by
  have hF : PowerSeries.map (parameterCoordinateLaurentOver S i).toRingHom (scalarElementaryKernel S s u) =
      scalarKernel (PowerSeries.map (parameterCoordinateLaurentOver S i).toRingHom (elementarySeries S))
        s (fun j => HahnSeries.C (MvPolynomial.C (u j))) := by
    rw [scalarElementaryKernel, scalarKernel_map]
    congr 1
    funext j
    exact parameterCoordinateLaurentOver_C S i (u j)
  have hG : PowerSeries.map (HahnSeries.C : SymmetricFunction S →+* LaurentSeries (SymmetricFunction S))
      (scalarElementaryKernel S s u) =
      scalarKernel (PowerSeries.map (HahnSeries.C : SymmetricFunction S →+* LaurentSeries (SymmetricFunction S))
        (elementarySeries S)) s (fun j => HahnSeries.C (MvPolynomial.C (u j))) := by
    rw [scalarElementaryKernel, scalarKernel_map]
  apply geometricFactors_cancel
  have h := scalarKernel_factors
    (PowerSeries.map (parameterCoordinateLaurentOver S i).toRingHom (elementarySeries S))
    (PowerSeries.map (HahnSeries.C : SymmetricFunction S →+* LaurentSeries (SymmetricFunction S)) (elementarySeries S))
    (HahnSeries.single (-1 : ℤ) (1 : SymmetricFunction S))
    (HahnSeries.single (-1 : ℤ) (MvPolynomial.C (algebraMap RationalFunction S (parameter i.rev))))
    (parameterCoordinateLaurentOver_elementarySeries_factor S i)
    s (fun j => HahnSeries.C (MvPolynomial.C (u j)))
  rw [← hF, ← hG] at h
  simpa only [HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, zero_add, one_mul] using h

end LeanSF.CoefficientField

end

/-! ## ScalarMacdonaldKernel -/

section

/-! The concrete finite Macdonald difference kernel for the actual coordinate D0 operator. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel

variable (S : Type*) [CommRing S] [Algebra ℚ S] [Algebra RationalFunction S]

noncomputable def coordinateExteriorSeriesOver (i : Fin 2) : PowerSeries (SymmetricFunction S) :=
  PowerSeries.map (parameterCoordinatesOver S i).toAlgHom.toRingHom (vertexExteriorSeries S)

@[simp] theorem coordinateExteriorSeriesOver_zero (i : Fin 2) :
    PowerSeries.coeff 0 (coordinateExteriorSeriesOver S i) = 1 := by
  simp only [coordinateExteriorSeriesOver, PowerSeries.coeff_map, vertexExteriorSeries, PowerSeries.coeff_mk,
    pow_zero, elementary_zero, one_smul, map_one]

theorem scalarElementaryKernel_shift {ι : Type*} [DecidableEq ι]
    (i : Fin 2) (s : Finset ι) (u : ι → S) (j : ι) (hj : j ∈ s) :
    scalarElementaryKernel S s u * PowerSeries.rescale (MvPolynomial.C (u j)) (coordinateExteriorSeriesOver S i) =
      scalarElementaryKernel S s (Function.update u j (algebraMap RationalFunction S (parameter i) * u j)) := by
  have hf : Function.update (fun k => (MvPolynomial.C (u k) : SymmetricFunction S)) j
      (MvPolynomial.C (algebraMap RationalFunction S (parameter i)) * MvPolynomial.C (u j)) =
        fun k => MvPolynomial.C (Function.update u j (algebraMap RationalFunction S (parameter i) * u j) k) := by
    funext k
    by_cases hk : k = j
    · subst k
      simp only [Function.update_self, map_mul]
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
  have h := scalarKernel_shift (coordinateExteriorSeriesOver S i) (elementarySeries S)
    (MvPolynomial.C (algebraMap RationalFunction S (parameter i)))
    (coordinateExteriorOver_mul_elementary S i) s (fun k => MvPolynomial.C (u k)) j hj
  rw [hf] at h
  rw [mul_comm]
  exact h

end LeanSF.CoefficientField

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel

variable (S : Type*) [Field S] [Algebra ℚ S] [Algebra RationalFunction S]

theorem coordinateD0_scalar_kernel {ι : Type*} [DecidableEq ι]
    (i : Fin 2) (s : Finset ι) (u : ι → S) (hu : Set.InjOn u s) (h0 : ∀ j ∈ s, u j ≠ 0) :
    coordinateModeSeriesOver S i 0 (scalarElementaryKernel S s u) =
      PowerSeries.C (MvPolynomial.C ((algebraMap RationalFunction S (parameter i.rev)) ^ s.card)) *
        scalarElementaryKernel S s u +
      ∑ j ∈ s, PowerSeries.C (MvPolynomial.C
        ((1 - algebraMap RationalFunction S (parameter i.rev)) *
          differenceWeight s u (algebraMap RationalFunction S (parameter i.rev)) j)) *
        scalarElementaryKernel S s (Function.update u j (algebraMap RationalFunction S (parameter i) * u j)) := by
  let K := scalarElementaryKernel S s u
  let F := coordinateExteriorSeriesOver S i
  let b := algebraMap RationalFunction S (parameter i.rev)
  let R : PowerSeries (LaurentSeries (SymmetricFunction S)) :=
    geometricRatio s (fun j => HahnSeries.single (-1 : ℤ) (MvPolynomial.C (u j)))
    (HahnSeries.C (MvPolynomial.C b))
  have hCT : laurentCoefficientSeries 0 (PowerSeries.C (F : LaurentSeries (SymmetricFunction S)) * R) =
      PowerSeries.C (MvPolynomial.C (b ^ s.card)) +
        ∑ j ∈ s, PowerSeries.C (MvPolynomial.C ((1 - b) * differenceWeight s u b j)) *
          PowerSeries.rescale (MvPolynomial.C (u j)) F :=
    geometricRatio_constantTerm (MvPolynomial.C : S →+* SymmetricFunction S) s u b hu h0 F
      (coordinateExteriorSeriesOver_zero S i)
  calc
    _ = laurentCoefficientSeries 0 (PowerSeries.map (parameterCoordinateLaurentOver S i).toRingHom K *
        PowerSeries.C (F : LaurentSeries (SymmetricFunction S))) := coordinateModeSeriesOver_laurent S i 0 K
    _ = laurentCoefficientSeries 0 ((R * PowerSeries.map
        (HahnSeries.C : SymmetricFunction S →+* LaurentSeries (SymmetricFunction S)) K) *
          PowerSeries.C (F : LaurentSeries (SymmetricFunction S))) := by rw [scalarElementaryKernel_laurent_ratio]
    _ = laurentCoefficientSeries 0 (PowerSeries.map
        (HahnSeries.C : SymmetricFunction S →+* LaurentSeries (SymmetricFunction S)) K *
          (PowerSeries.C (F : LaurentSeries (SymmetricFunction S)) * R)) := by congr 1; ring
    _ = K * laurentCoefficientSeries 0 (PowerSeries.C (F : LaurentSeries (SymmetricFunction S)) * R) :=
      laurentCoefficientSeries_map_mul 0 K _
    _ = _ := by
      rw [hCT, mul_add, Finset.mul_sum]
      congr 1
      · exact mul_comm _ _
      · apply Finset.sum_congr rfl
        intro j hj
        rw [mul_left_comm]
        rw [show K * PowerSeries.rescale (MvPolynomial.C (u j)) F =
          scalarElementaryKernel S s (Function.update u j (algebraMap RationalFunction S (parameter i) * u j)) from
            scalarElementaryKernel_shift S i s u j hj]

end LeanSF.CoefficientField

end

