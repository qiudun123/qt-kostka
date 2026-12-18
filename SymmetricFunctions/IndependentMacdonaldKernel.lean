module

public import SymmetricFunctions.ScalarMacdonaldKernel
public import SymmetricFunctions.KernelModeBaseChange

/-! The full finite coordinate D0 kernel at actual independent variables, faithfully connected to the original kernel. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel

abbrev IndependentVariableField (ι : Type*) := FractionRing (MvPolynomial ι RationalFunction)

noncomputable def independentElementaryKernel (ι : Type*) (s : Finset ι) :
    PowerSeries (SymmetricFunction (IndependentVariableField ι)) :=
  scalarElementaryKernel (IndependentVariableField ι) s (independentNode RationalFunction)

theorem kernelCoefficientEmbedding_series_injective (ι : Type*) :
    Function.Injective (PowerSeries.map (kernelCoefficientEmbedding RationalFunction ι).toRingHom) := by
  intro F G h
  apply PowerSeries.ext
  intro n
  apply kernelCoefficientEmbedding_injective RationalFunction ι
  have hc := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hc
  exact hc

@[simp] theorem kernelCoefficientEmbedding_elementaryKernel (ι : Type*) (s : Finset ι) :
    PowerSeries.map (kernelCoefficientEmbedding RationalFunction ι).toRingHom (elementaryKernel s) =
      independentElementaryKernel ι s :=
  kernelCoefficientEmbedding_finiteKernel RationalFunction ι s

theorem independent_coordinateD0_kernel {ι : Type*} [DecidableEq ι] (i : Fin 2) (s : Finset ι) :
    coordinateModeSeriesOver (IndependentVariableField ι) i 0 (independentElementaryKernel ι s) =
      PowerSeries.C (MvPolynomial.C
        ((algebraMap RationalFunction (IndependentVariableField ι) (parameter i.rev)) ^ s.card)) *
          independentElementaryKernel ι s +
      ∑ j ∈ s, PowerSeries.C (MvPolynomial.C
        ((1 - algebraMap RationalFunction (IndependentVariableField ι) (parameter i.rev)) *
          differenceWeight s (independentNode RationalFunction)
            (algebraMap RationalFunction (IndependentVariableField ι) (parameter i.rev)) j)) *
        scalarElementaryKernel (IndependentVariableField ι) s
          (Function.update (independentNode RationalFunction) j
            (algebraMap RationalFunction (IndependentVariableField ι) (parameter i) * independentNode RationalFunction j)) :=
  coordinateD0_scalar_kernel (IndependentVariableField ι) i s (independentNode RationalFunction)
    independentNode_injective.injOn (fun j _ => independentNode_ne_zero j)

theorem embedded_coordinateD0_kernel {ι : Type*} [DecidableEq ι] (i : Fin 2) (s : Finset ι) :
    PowerSeries.map (kernelCoefficientEmbedding RationalFunction ι).toRingHom
      (parameterCoordinateDSeries i 0 (elementaryKernel s)) =
      PowerSeries.C (MvPolynomial.C
        ((algebraMap RationalFunction (IndependentVariableField ι) (parameter i.rev)) ^ s.card)) *
          independentElementaryKernel ι s +
      ∑ j ∈ s, PowerSeries.C (MvPolynomial.C
        ((1 - algebraMap RationalFunction (IndependentVariableField ι) (parameter i.rev)) *
          differenceWeight s (independentNode RationalFunction)
            (algebraMap RationalFunction (IndependentVariableField ι) (parameter i.rev)) j)) *
        scalarElementaryKernel (IndependentVariableField ι) s
          (Function.update (independentNode RationalFunction) j
            (algebraMap RationalFunction (IndependentVariableField ι) (parameter i) * independentNode RationalFunction j)) := by
  rw [kernelCoefficientEmbedding_parameterCoordinateDSeries, kernelCoefficientEmbedding_elementaryKernel]
  exact independent_coordinateD0_kernel i s

end LeanSF.CoefficientField
