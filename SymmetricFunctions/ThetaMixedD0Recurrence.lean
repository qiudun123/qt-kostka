module

public import SymmetricFunctions.MacdonaldSingleRowThetaRecurrence
public import SymmetricFunctions.AddOneComplete

/-! The actual mixed elementary/complete Theta D0 recurrence. The complete
direction retains the full preceding mixed operator, and the second vertex
mode remains the genuine Pi conjugate of D2. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def thetaMixed (m k l : ℕ) : Module.End RationalFunction Symmetric :=
  (thetaElementary l).comp ((thetaElementary k).comp (thetaComplete m))

noncomputable def piConjugateD (r : ℕ) : Module.End RationalFunction Symmetric :=
  macdonaldPi.toLinearMap.comp ((macdonaldD r).comp macdonaldPi.symm.toLinearMap)

theorem addM_divideM_mixed (m k l : ℕ) :
    addMAlphabet (divideM (elementary RationalFunction l * elementary RationalFunction k *
      complete RationalFunction m)) =
      Polynomial.C (divideM (elementary RationalFunction l * elementary RationalFunction k *
        complete RationalFunction m)) +
      (if 0 < m then Polynomial.X * addMAlphabet
        (divideM (elementary RationalFunction l * elementary RationalFunction k *
          complete RationalFunction (m - 1))) else 0) +
      (if 0 < k then Polynomial.X * Polynomial.C
        (divideM (elementary RationalFunction l * elementary RationalFunction (k - 1) *
          complete RationalFunction m)) else 0) +
      (if 0 < l then Polynomial.X * Polynomial.C
        (divideM (elementary RationalFunction (l - 1) * elementary RationalFunction k *
          complete RationalFunction m)) else 0) +
      (if 0 < k ∧ 0 < l then Polynomial.X ^ 2 * Polynomial.C
        (divideM (elementary RationalFunction (l - 1) * elementary RationalFunction (k - 1) *
          complete RationalFunction m)) else 0) := by
  have hH (n : ℕ) : addMAlphabet (divideM (complete RationalFunction (n + 1))) =
      Polynomial.C (divideM (complete RationalFunction (n + 1))) +
        Polynomial.X * addMAlphabet (divideM (complete RationalFunction n)) := by
    rw [addMAlphabet_apply, multiplyM_divideM]
    apply Polynomial.ext
    intro r
    simp only [Polynomial.coe_mapAlgHom, Polynomial.coeff_map,
      coeff_addOneAlphabet_complete, Polynomial.coeff_add, Polynomial.coeff_C]
    cases r <;> simp [addMAlphabet_apply, multiplyM_divideM,
      coeff_addOneAlphabet_complete, Nat.add_sub_add_right]
  cases m <;> cases k <;> cases l
  all_goals simp only [Nat.zero_lt_succ, Nat.lt_irrefl,
    Nat.add_sub_cancel, and_true, and_false, ite_true, ite_false,
    elementary_zero, complete_zero, map_mul, map_one,
    addM_divideM_elementary_succ, hH]
  all_goals ring

theorem D0_mul_divideM_mixed (m k l : ℕ) (f : Symmetric) :
    D0 (divideM (elementary RationalFunction l * elementary RationalFunction k *
      complete RationalFunction m) * f) -
      divideM (elementary RationalFunction l * elementary RationalFunction k *
        complete RationalFunction m) * D0 f =
      (if 0 < m then macdonaldD 1
        (divideM (elementary RationalFunction l * elementary RationalFunction k *
          complete RationalFunction (m - 1)) * f) else 0) +
      (if 0 < k then divideM
        (elementary RationalFunction l * elementary RationalFunction (k - 1) *
          complete RationalFunction m) * macdonaldD 1 f else 0) +
      (if 0 < l then divideM
        (elementary RationalFunction (l - 1) * elementary RationalFunction k *
          complete RationalFunction m) * macdonaldD 1 f else 0) +
      (if 0 < k ∧ 0 < l then divideM
        (elementary RationalFunction (l - 1) * elementary RationalFunction (k - 1) *
          complete RationalFunction m) * macdonaldD 2 f else 0) := by
  let C := polynomialCoefficientContract RationalFunction Symmetric (fun r => macdonaldD (0 + r) f)
  have hshift (P : Symmetric) : C (Polynomial.X * addMAlphabet P) = macdonaldD 1 (P * f) := by
    rw [mul_comm Polynomial.X, ← pow_one (Polynomial.X : Polynomial Symmetric)]
    dsimp only [C]
    rw [polynomialCoefficientContract_mul_X_pow]
    simpa only [Nat.cast_add, Nat.cast_one, zero_add, add_comm] using (macdonaldD_mul 1 P f).symm
  have hmon (n : ℕ) (P : Symmetric) : C (Polynomial.X ^ n * Polynomial.C P) =
      P * macdonaldD n f := by
    rw [mul_comm]
    dsimp only [C]
    rw [polynomialCoefficientContract_mul_X_pow, polynomialCoefficientContract_C]
    simp only [zero_add]
    ring
  have hX (P : Symmetric) : C (Polynomial.X * Polynomial.C P) = P * macdonaldD 1 f := by
    simpa only [pow_one, Nat.cast_one] using hmon 1 P
  change macdonaldD 0 _ - _ = _
  rw [macdonaldD_mul, addM_divideM_mixed]
  change C _ - _ = _
  by_cases hm : 0 < m <;> by_cases hk : 0 < k <;> by_cases hl : 0 < l
  all_goals simp only [hm, hk, hl, and_true, and_false, ite_true, ite_false,
    map_add, hshift, hX, hmon, C, polynomialCoefficientContract_C,
    Nat.cast_zero, Nat.cast_ofNat, add_zero, D0]
  all_goals ring

theorem D0_thetaMixed_commutator (m k l : ℕ) {f : Symmetric} {n : ℕ}
    (hf : IsHomogeneous f n) (hn : 0 < n) :
    D0 (thetaMixed m k l f) - thetaMixed m k l (D0 f) =
      (if 0 < m then piConjugateD 1 (thetaMixed (m - 1) k l f) else 0) +
      (if 0 < k then thetaMixed m (k - 1) l (piConjugateD 1 f) else 0) +
      (if 0 < l then thetaMixed m k (l - 1) (piConjugateD 1 f) else 0) +
      (if 0 < k ∧ 0 < l then thetaMixed m (k - 1) (l - 1) (piConjugateD 2 f) else 0) := by
  have hA (a b c : ℕ) {g : Symmetric} {d : ℕ} (hg : IsHomogeneous g d) (hd : 0 < d) :
      thetaMixed a b c g = macdonaldPi
        (divideM (elementary RationalFunction c * elementary RationalFunction b *
          complete RationalFunction a) * macdonaldPi.symm g) := by
    rw [thetaMixed, LinearMap.comp_apply, LinearMap.comp_apply,
      thetaElementary, thetaElementary, thetaComplete,
      theta_comp, theta_comp, theta_of_isHomogeneous_pos _ hg hd]
  have hG (r : ℕ) : IsHomogeneous (piConjugateD r f) (n + r) := by
    dsimp only [piConjugateD, LinearMap.comp_apply, LinearEquiv.coe_coe]
    apply macdonaldPi_isHomogeneous
    simpa only [← Nat.cast_add, Int.toNat_natCast] using
      macdonaldD_isHomogeneous (r : ℤ) (macdonaldPi_symm_isHomogeneous hf)
  have hfirst (a b c : ℕ) : piConjugateD 1 (thetaMixed a b c f) =
      macdonaldPi (macdonaldD 1
        (divideM (elementary RationalFunction c * elementary RationalFunction b *
          complete RationalFunction a) * macdonaldPi.symm f)) := by
    rw [hA a b c hf hn]
    simp only [piConjugateD, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, Nat.cast_one]
  have hrest (a b c r : ℕ) : thetaMixed a b c (piConjugateD r f) =
      macdonaldPi (divideM (elementary RationalFunction c * elementary RationalFunction b *
        complete RationalFunction a) * macdonaldD r (macdonaldPi.symm f)) := by
    rw [hA a b c (hG r) (by omega)]
    simp only [piConjugateD, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  rw [hA m k l hf hn, hA m k l (D0_isHomogeneous hf) hn,
    D0_macdonaldPi, ← D0_macdonaldPi_symm, ← map_sub,
    D0_mul_divideM_mixed]
  by_cases hm : 0 < m <;> by_cases hk : 0 < k <;> by_cases hl : 0 < l
  all_goals simp only [hm, hk, hl, and_true, and_false, ite_true, ite_false,
    map_add, map_zero, hfirst, hrest, Nat.cast_one, Nat.cast_ofNat]

theorem D0_thetaMixed_row (m k l j : ℕ) (hj : 0 < j) :
    D0 (thetaMixed m k l (modifiedMacdonald (Nat.Partition.indiscrete j))) -
      (t + (1 - t) * q ^ j) • thetaMixed m k l (modifiedMacdonald (Nat.Partition.indiscrete j)) =
      (if 0 < m then piConjugateD 1
        (thetaMixed (m - 1) k l (modifiedMacdonald (Nat.Partition.indiscrete j))) else 0) +
      (if 0 < k then thetaMixed m (k - 1) l
        (piConjugateD 1 (modifiedMacdonald (Nat.Partition.indiscrete j))) else 0) +
      (if 0 < l then thetaMixed m k (l - 1)
        (piConjugateD 1 (modifiedMacdonald (Nat.Partition.indiscrete j))) else 0) +
      (if 0 < k ∧ 0 < l then thetaMixed m (k - 1) (l - 1)
        (piConjugateD 2 (modifiedMacdonald (Nat.Partition.indiscrete j))) else 0) := by
  have h := D0_thetaMixed_commutator m k l
    (modifiedMacdonald_isHomogeneous (Nat.Partition.indiscrete j)) hj
  rw [modifiedMacdonald_eigenvalue, partitionCandidateEigenvalue_indiscrete, map_smul] at h
  exact h

end LeanSF.CoefficientField
