module

public import SymmetricFunctions.CoefficientField
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import all Mathlib.RingTheory.OreLocalization.Basic

/-! An invertible rational specialization detects injectivity over Q(q,t). -/

public section

namespace LeanSF.ParameterMatrixSpecialization

open CoefficientField

theorem mulVec_injective_of_origin_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ParameterPolynomial)
    (hzero : Function.Injective ((A.map (MvPolynomial.eval (fun _ => (0 : ℚ)))).mulVec)) :
    Function.Injective ((A.map (algebraMap ParameterPolynomial RationalFunction)).mulVec) := by
  have hu := Matrix.mulVec_injective_iff_isUnit.mp hzero
  have hd0 : (A.map (MvPolynomial.eval (fun _ => (0 : ℚ)))).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have hd : A.det ≠ 0 := by
    intro hz
    apply hd0
    exact ((MvPolynomial.eval (fun _ => (0 : ℚ))).map_det A).symm.trans
      (by rw [hz, map_zero])
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  intro hz
  apply hd
  apply polynomialEmbedding_injective
  exact ((algebraMap ParameterPolynomial RationalFunction).map_det A).trans
    (by simpa using hz)

end LeanSF.ParameterMatrixSpecialization
