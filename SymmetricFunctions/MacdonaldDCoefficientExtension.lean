module

public import SymmetricFunctions.CoefficientLinearExtension
public import SymmetricFunctions.D0Operator

/-! Actual Macdonald modes extended linearly in independent polynomial and homogeneous series variables. -/

@[expose] public section

namespace LeanSF.CoefficientField

variable {σ : Type*}

noncomputable def macdonaldDPolynomial (k : ℤ) :
    MvPolynomial σ Symmetric →ₗ[RationalFunction] MvPolynomial σ Symmetric :=
  mvPolynomialLinearExtension (macdonaldD k)

@[simp] theorem coeff_macdonaldDPolynomial (k : ℤ) (f : MvPolynomial σ Symmetric) (d : σ →₀ ℕ) :
    (macdonaldDPolynomial k f).coeff d = macdonaldD k (f.coeff d) := rfl

theorem macdonaldDPolynomial_mul_scalarPolynomial (k : ℤ) (p : MvPolynomial σ RationalFunction)
    (f : MvPolynomial σ Symmetric) :
    macdonaldDPolynomial k (MvPolynomial.map (algebraMap RationalFunction Symmetric) p * f) =
      MvPolynomial.map (algebraMap RationalFunction Symmetric) p * macdonaldDPolynomial k f :=
  mvPolynomialLinearExtension_mul_scalarPolynomial (macdonaldD k) p f

noncomputable def macdonaldDKernelSeries (k : ℤ) :
    PowerSeries (MvPolynomial σ Symmetric) →ₗ[RationalFunction] PowerSeries (MvPolynomial σ Symmetric) :=
  powerSeriesLinearExtension (macdonaldDPolynomial k)

@[simp] theorem coeff_coeff_macdonaldDKernelSeries (k : ℤ)
    (F : PowerSeries (MvPolynomial σ Symmetric)) (n : ℕ) (d : σ →₀ ℕ) :
    (PowerSeries.coeff n (macdonaldDKernelSeries k F)).coeff d =
      macdonaldD k ((PowerSeries.coeff n F).coeff d) := by
  rw [macdonaldDKernelSeries, coeff_powerSeriesLinearExtension, coeff_macdonaldDPolynomial]

end LeanSF.CoefficientField
