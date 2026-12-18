module

public import SymmetricFunctions.CoefficientAdams
public import SymmetricFunctions.PowerRingHom

/-! Adams operations on actual symmetric functions, including the q,t coefficient action. -/

@[expose] public section

namespace LeanSF.CoefficientField

noncomputable def coordinateAdams (n : ℕ+) :
    MvPolynomial ℕ+ RationalFunction →+* MvPolynomial ℕ+ RationalFunction :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (adams n).toRingHom)
    (fun k => MvPolynomial.X (n * k))

@[simp] theorem coordinateAdams_C (n : ℕ+) (r : RationalFunction) :
    coordinateAdams n (MvPolynomial.C r) = MvPolynomial.C (adams n r) := by
  simp only [coordinateAdams, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  rfl

@[simp] theorem coordinateAdams_X (n k : ℕ+) :
    coordinateAdams n (MvPolynomial.X k) = MvPolynomial.X (n * k) :=
  MvPolynomial.eval₂Hom_X' _ _ _

noncomputable def symmetricAdams (n : ℕ+) :
    SymmetricFunction RationalFunction →+* SymmetricFunction RationalFunction :=
  (SymmetricFunction.positivePowerSumAlgEquiv RationalFunction).toAlgHom.toRingHom.comp
    ((coordinateAdams n).comp
      (SymmetricFunction.positivePowerSumAlgEquiv RationalFunction).symm.toAlgHom.toRingHom)

@[simp] theorem symmetricAdams_C (n : ℕ+) (r : RationalFunction) :
    symmetricAdams n (MvPolynomial.C r) = MvPolynomial.C (adams n r) := by
  change SymmetricFunction.positivePowerSumAlgEquiv RationalFunction
    (coordinateAdams n ((SymmetricFunction.positivePowerSumAlgEquiv RationalFunction).symm
      (MvPolynomial.C r))) = _
  rw [SymmetricFunction.positivePowerSumAlgEquiv_symm_C, coordinateAdams_C,
    SymmetricFunction.positivePowerSumAlgEquiv_C]

@[simp] theorem symmetricAdams_powerSum (n k : ℕ+) :
    symmetricAdams n (SymmetricFunction.powerSum RationalFunction k) =
      SymmetricFunction.powerSum RationalFunction (n * k) := by
  change SymmetricFunction.positivePowerSumAlgEquiv RationalFunction
    (coordinateAdams n ((SymmetricFunction.positivePowerSumAlgEquiv RationalFunction).symm
      (SymmetricFunction.powerSum RationalFunction k))) = _
  rw [SymmetricFunction.positivePowerSumAlgEquiv_symm_powerSum, coordinateAdams_X,
    SymmetricFunction.positivePowerSumAlgEquiv_X]

theorem symmetricAdams_smul (n : ℕ+) (r : RationalFunction) (f : SymmetricFunction RationalFunction) :
    symmetricAdams n (r • f) = adams n r • symmetricAdams n f := by
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, symmetricAdams_C]

theorem symmetricAdams_one : symmetricAdams 1 = RingHom.id (SymmetricFunction RationalFunction) := by
  apply SymmetricFunction.power_ringHom_ext
  · intro r
    simp only [symmetricAdams_C, adams_one, AlgHom.id_apply, RingHom.id_apply]
  · intro k
    simp only [symmetricAdams_powerSum, one_mul, RingHom.id_apply]

theorem symmetricAdams_mul (m n : ℕ+) :
    symmetricAdams (m * n) = (symmetricAdams m).comp (symmetricAdams n) := by
  apply SymmetricFunction.power_ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, symmetricAdams_C, adams_mul, AlgHom.comp_apply]
  · intro k
    simp only [RingHom.comp_apply, symmetricAdams_powerSum, mul_assoc]

noncomputable def symmetricAdamsAlg (n : ℕ+) :
    SymmetricFunction RationalFunction →ₐ[ℚ] SymmetricFunction RationalFunction where
  toRingHom := symmetricAdams n
  commutes' r := by
    change symmetricAdams n (MvPolynomial.C (algebraMap ℚ RationalFunction r)) =
      MvPolynomial.C (algebraMap ℚ RationalFunction r)
    rw [symmetricAdams_C, (adams n).commutes]

@[simp] theorem symmetricAdamsAlg_apply (n : ℕ+) (f : SymmetricFunction RationalFunction) :
    symmetricAdamsAlg n f = symmetricAdams n f := rfl

end LeanSF.CoefficientField
