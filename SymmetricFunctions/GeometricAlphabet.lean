module

public import SymmetricFunctions.PowerEvaluationInto
public import SymmetricFunctions.PowerScale
public import SymmetricFunctions.OneAlphabet
public import SymmetricFunctions.DegreeScale
public import SymmetricFunctions.AddOneComplete

/-! A genuine geometric power-sum evaluation, its inverse-scaling semantics and finite alphabet self-similarity. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

variable (R : Type*) [Field R] [Algebra ℚ R]

noncomputable def geometricAlphabet (q : R) : SymmetricFunction R →ₐ[R] R :=
  powerEvaluationInto R R (fun j => (1 - q ^ (j : ℕ))⁻¹)

@[simp] theorem geometricAlphabet_powerSum (q : R) (j : ℕ+) :
    geometricAlphabet R q (powerSum R j) = (1 - q ^ (j : ℕ))⁻¹ :=
  powerEvaluationInto_powerSum R R _ j

noncomputable def oneMinusPowerUnit (q : R) (hq : ∀ j : ℕ+, 1 - q ^ (j : ℕ) ≠ 0)
    (j : ℕ+) : Rˣ := Units.mk0 (1 - q ^ (j : ℕ)) (hq j)

theorem geometricAlphabet_eq_inverseScale (q : R) (hq : ∀ j : ℕ+, 1 - q ^ (j : ℕ) ≠ 0) :
    geometricAlphabet R q = (oneAlphabet R).comp (powerScaleEquiv R (oneMinusPowerUnit R q hq)).symm.toAlgHom := by
  apply power_algHom_ext
  intro j
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, powerScaleEquiv_symm_powerSum, map_smul,
    show oneAlphabet R (powerSum R j) = 1 from oneAlphabet_powerSumAux R j j.property,
    geometricAlphabet_powerSum]
  simp only [oneMinusPowerUnit, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul, mul_one]

theorem geometricAlphabet_selfSimilar (q : R) (hq : ∀ j : ℕ+, 1 - q ^ (j : ℕ) ≠ 0) :
    ((Polynomial.aeval (R := R) (1 : R)).comp
      (Polynomial.mapAlgHom ((geometricAlphabet R q).comp (degreeScale R q)))).comp (addOneAlphabet R) =
      geometricAlphabet R q := by
  apply power_algHom_ext
  intro j
  simp only [AlgHom.comp_apply, addOneAlphabet_powerSum, map_add, Polynomial.coe_mapAlgHom,
    Polynomial.map_C, Polynomial.map_X, Polynomial.aeval_C,
    map_pow, Polynomial.aeval_X, one_pow, AlgHom.coe_toRingHom,
    Algebra.algebraMap_self, RingHom.id_apply, degreeScale_powerSum, map_smul,
    geometricAlphabet_powerSum, smul_eq_mul]
  field_simp [hq j]
  ring

theorem geometricAlphabet_complete_sum (q : R) (hq : ∀ j : ℕ+, 1 - q ^ (j : ℕ) ≠ 0) (n : ℕ) :
    geometricAlphabet R q (complete R n) =
      ∑ j ∈ Finset.range (n + 1), q ^ j * geometricAlphabet R q (complete R j) := by
  have h := DFunLike.congr_fun (geometricAlphabet_selfSimilar R q hq) (complete R n)
  simp only [AlgHom.comp_apply, addOneAlphabet_complete, map_sum, map_mul,
    Polynomial.coe_mapAlgHom, Polynomial.map_C, Polynomial.map_X,
    Polynomial.aeval_C, map_pow, Polynomial.aeval_X, one_pow, mul_one,
    AlgHom.coe_toRingHom, Algebra.algebraMap_self,
    RingHom.id_apply, degreeScale_complete, map_smul, smul_eq_mul] at h
  rw [← h]
  simpa only [Nat.add_sub_cancel] using
    (Finset.sum_range_reflect (fun j => q ^ j * geometricAlphabet R q (complete R j)) (n + 1))

theorem geometricAlphabet_complete_recurrence (q : R) (hq : ∀ j : ℕ+, 1 - q ^ (j : ℕ) ≠ 0) (n : ℕ) :
    (1 - q ^ (n + 1)) * geometricAlphabet R q (complete R (n + 1)) =
      geometricAlphabet R q (complete R n) := by
  have hs := geometricAlphabet_complete_sum R q hq (n + 1)
  rw [Finset.sum_range_succ, ← geometricAlphabet_complete_sum R q hq n] at hs
  rw [sub_mul, one_mul]
  exact sub_eq_iff_eq_add.mpr hs

theorem geometricAlphabet_complete (q : R) (hq : ∀ j : ℕ+, 1 - q ^ (j : ℕ) ≠ 0) (n : ℕ) :
    geometricAlphabet R q (complete R n) = (∏ j ∈ Finset.range n, (1 - q ^ (j + 1)))⁻¹ := by
  induction n with
  | zero => simp only [complete_zero, map_one, Finset.range_zero, Finset.prod_empty, inv_one]
  | succ n ih =>
    have hne : 1 - q ^ (n + 1) ≠ 0 := hq ⟨n + 1, Nat.succ_pos n⟩
    apply mul_left_cancel₀ hne
    rw [geometricAlphabet_complete_recurrence R q hq, ih, Finset.prod_range_succ, mul_inv_rev]
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

theorem geometricAlphabet_complete_ne_zero (q : R)
    (hq : ∀ j : ℕ+, 1 - q ^ (j : ℕ) ≠ 0) (n : ℕ) :
    geometricAlphabet R q (complete R n) ≠ 0 := by
  rw [geometricAlphabet_complete R q hq]
  apply inv_ne_zero
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => hq ⟨j + 1, Nat.succ_pos j⟩)

end LeanSF.SymmetricFunction
