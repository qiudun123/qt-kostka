module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Finsupp.Defs

/-! Coefficientwise extensions of linear maps, without multiplicativity assumptions. -/

@[expose] public section

namespace LeanSF

noncomputable def powerSeriesModuleMap {R A B : Type*} [CommSemiring R]
    [Semiring A] [Semiring B] [Module R A] [Module R B] (L : A →ₗ[R] B) :
    PowerSeries A →ₗ[R] PowerSeries B where
  toFun F := PowerSeries.mk (fun n => L (PowerSeries.coeff n F))
  map_add' F G := by ext n; simp
  map_smul' r F := by ext n; simp

@[simp] theorem coeff_powerSeriesModuleMap {R A B : Type*} [CommSemiring R]
    [Semiring A] [Semiring B] [Module R A] [Module R B] (L : A →ₗ[R] B)
    (F : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff n (powerSeriesModuleMap L F) = L (PowerSeries.coeff n F) := by
  simp [powerSeriesModuleMap]

variable {R A B C σ : Type*} [CommSemiring R]
  [CommSemiring A] [CommSemiring B] [CommSemiring C]
  [Algebra R A] [Algebra R B] [Algebra R C]

noncomputable def powerSeriesLinearExtension (L : A →ₗ[R] B) :
    PowerSeries A →ₗ[R] PowerSeries B := powerSeriesModuleMap L

@[simp] theorem coeff_powerSeriesLinearExtension (L : A →ₗ[R] B)
    (F : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff n (powerSeriesLinearExtension L F) = L (PowerSeries.coeff n F) :=
  by simp [powerSeriesLinearExtension]

@[simp] theorem powerSeriesLinearExtension_id :
    powerSeriesLinearExtension (LinearMap.id : A →ₗ[R] A) = LinearMap.id := by
  ext F n
  simp

theorem powerSeriesLinearExtension_comp (L : A →ₗ[R] B) (M : B →ₗ[R] C) :
    powerSeriesLinearExtension (M.comp L) =
      (powerSeriesLinearExtension M).comp (powerSeriesLinearExtension L) := by
  ext F n
  simp

theorem powerSeriesLinearExtension_algHom (φ : A →ₐ[R] B) (F : PowerSeries A) :
    powerSeriesLinearExtension φ.toLinearMap F = PowerSeries.map φ.toRingHom F := by
  ext n
  simp

noncomputable def mvPolynomialLinearExtension (L : A →ₗ[R] B) :
    MvPolynomial σ A →ₗ[R] MvPolynomial σ B where
  toFun f := AddMonoidAlgebra.ofCoeff (Finsupp.mapRange.linearMap L f.coeff)
  map_add' f g := by ext d; exact map_add L _ _
  map_smul' r f := by ext d; exact L.map_smul r _

@[simp] theorem coeff_mvPolynomialLinearExtension (L : A →ₗ[R] B)
    (f : MvPolynomial σ A) (d : σ →₀ ℕ) :
    (mvPolynomialLinearExtension L f).coeff d = L (f.coeff d) := rfl

@[simp] theorem mvPolynomialLinearExtension_id :
    mvPolynomialLinearExtension (σ := σ) (LinearMap.id : A →ₗ[R] A) = LinearMap.id := by
  ext f d
  simp

theorem mvPolynomialLinearExtension_comp (L : A →ₗ[R] B) (M : B →ₗ[R] C) :
    mvPolynomialLinearExtension (σ := σ) (M.comp L) =
      (mvPolynomialLinearExtension M).comp (mvPolynomialLinearExtension L) := by
  ext f d
  simp

theorem mvPolynomialLinearExtension_algHom (φ : A →ₐ[R] B) (f : MvPolynomial σ A) :
    mvPolynomialLinearExtension φ.toLinearMap f = MvPolynomial.map φ.toRingHom f := by
  ext d
  rw [coeff_mvPolynomialLinearExtension, MvPolynomial.coeff_map]
  rfl

@[simp] theorem mvPolynomialLinearExtension_monomial (L : A →ₗ[R] B)
    (d : σ →₀ ℕ) (a : A) :
    mvPolynomialLinearExtension L (MvPolynomial.monomial d a) = MvPolynomial.monomial d (L a) := by
  classical
  ext e
  simp only [coeff_mvPolynomialLinearExtension, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

@[simp] theorem mvPolynomialLinearExtension_C (L : A →ₗ[R] B) (a : A) :
    mvPolynomialLinearExtension (σ := σ) L (MvPolynomial.C a) = MvPolynomial.C (L a) :=
  mvPolynomialLinearExtension_monomial L 0 a

@[simp] theorem powerSeriesLinearExtension_C (L : A →ₗ[R] B) (a : A) :
    powerSeriesLinearExtension L (PowerSeries.C a) = PowerSeries.C (L a) := by
  ext n
  simp only [coeff_powerSeriesLinearExtension, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem mvPolynomialLinearExtension_mul_scalarPolynomial (L : A →ₗ[R] B)
    (p : MvPolynomial σ R) (f : MvPolynomial σ A) :
    mvPolynomialLinearExtension L (MvPolynomial.map (algebraMap R A) p * f) =
      MvPolynomial.map (algebraMap R B) p * mvPolynomialLinearExtension L f := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | monomial d r =>
    induction f using MvPolynomial.induction_on' with
    | add f g hf hg => simp only [mul_add, map_add, hf, hg]
    | monomial e a =>
      simp only [MvPolynomial.map_monomial, MvPolynomial.monomial_mul_monomial,
        mvPolynomialLinearExtension_monomial]
      congr 1
      simpa only [Algebra.smul_def] using L.map_smul r a

theorem powerSeriesLinearExtension_rescale (L : A →ₗ[R] B) (r : R) (F : PowerSeries A) :
    powerSeriesLinearExtension L (PowerSeries.rescale (algebraMap R A r) F) =
      PowerSeries.rescale (algebraMap R B r) (powerSeriesLinearExtension L F) := by
  ext n
  simp only [coeff_powerSeriesLinearExtension, PowerSeries.coeff_rescale, ← map_pow]
  simpa only [Algebra.smul_def] using L.map_smul (r ^ n) (PowerSeries.coeff n F)

end LeanSF
