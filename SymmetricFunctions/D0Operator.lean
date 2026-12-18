module

public import SymmetricFunctions.VertexLaurent
public import SymmetricFunctions.VertexCommutator
public import SymmetricFunctions.AddMAlphabet
public import SymmetricFunctions.D0Truncated

/-! Concrete Macdonald integer modes, their Laurent meaning, and the full self-adjoint D0 operator. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def macdonaldD (k : ℤ) : Symmetric →ₗ[RationalFunction] Symmetric :=
  vertexOperator RationalFunction denominatorUnit k

noncomputable def D0 : Symmetric →ₗ[RationalFunction] Symmetric := macdonaldD 0

theorem macdonaldD_laurent (k : ℤ) (f : Symmetric) :
    macdonaldD k f = (polynomialAtInverse (addMAlphabet f) *
      (vertexExteriorSeries RationalFunction : LaurentSeries Symmetric)).coeff k :=
  vertexOperator_eq_laurent_coeff RationalFunction denominatorUnit k f

theorem macdonaldD_one (k : ℤ) : macdonaldD k 1 = signedElementaryInt RationalFunction k :=
  vertexOperator_one RationalFunction denominatorUnit k

theorem macdonaldD_one_nat (k : ℕ) :
    macdonaldD k 1 = (-1 : RationalFunction) ^ k • elementary RationalFunction k := by
  rw [macdonaldD_one, signedElementaryInt_natCast]

theorem macdonaldD_one_of_neg {k : ℤ} (hk : k < 0) : macdonaldD k 1 = 0 := by
  rw [macdonaldD_one, signedElementaryInt_of_neg RationalFunction hk]

@[simp] theorem D0_one : D0 1 = 1 := by
  change macdonaldD (0 : ℤ) 1 = 1
  simpa only [Nat.cast_zero, pow_zero, one_smul, elementary_zero] using macdonaldD_one_nat 0

theorem macdonaldD_isHomogeneous (k : ℤ) {f : Symmetric} {n : ℕ} (hf : IsHomogeneous f n) :
    IsHomogeneous (macdonaldD k f) ((n : ℤ) + k).toNat :=
  vertexOperator_isHomogeneous RationalFunction denominatorUnit k hf

theorem macdonaldD_eq_zero_of_degree_lt (k : ℤ) {f : Symmetric} {n : ℕ}
    (hf : IsHomogeneous f n) (hnk : (n : ℤ) + k < 0) : macdonaldD k f = 0 :=
  vertexOperator_eq_zero_of_degree_lt RationalFunction denominatorUnit k hf hnk

theorem D0_eq_D0Truncated_of_coeff_bound (N : ℕ) (f : Symmetric)
    (hP : ∀ r, N < r → (addMAlphabet f).coeff r = 0) : D0 f = D0Truncated N f := by
  change polynomialCoefficientContract RationalFunction Symmetric
    (fun r => signedElementaryInt RationalFunction (0 + r)) (addMAlphabet f) = _
  rw [polynomialCoefficientContract_eq_sum_range RationalFunction Symmetric _ _ N hP,
    D0Truncated_apply]
  apply Finset.sum_congr rfl
  intro r _
  simp only [zero_add, signedElementaryInt_natCast, D0Term_apply]
  rw [coeff_addMAlphabet, smul_mul_assoc]

theorem D0_eq_D0Truncated {f : Symmetric} {n : ℕ} (hf : IsHomogeneous f n) :
    D0 f = D0Truncated n f :=
  D0_eq_D0Truncated_of_coeff_bound n f (fun r hr => coeff_addMAlphabet_eq_zero_of_degree_lt hf r hr)

theorem D0_isHomogeneous {f : Symmetric} {n : ℕ} (hf : IsHomogeneous f n) :
    IsHomogeneous (D0 f) n := by
  rw [D0_eq_D0Truncated hf]
  exact D0Truncated_isHomogeneous n hf

theorem D0_star_adjoint (f g : Symmetric) : starForm (D0 f) g = starForm f (D0 g) := by
  let N := max (addMAlphabet f).natDegree (addMAlphabet g).natDegree
  have hf : ∀ r, N < r → (addMAlphabet f).coeff r = 0 := by
    intro r hr
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    exact lt_of_le_of_lt (le_max_left _ _) hr
  have hg : ∀ r, N < r → (addMAlphabet g).coeff r = 0 := by
    intro r hr
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    exact lt_of_le_of_lt (le_max_right _ _) hr
  rw [D0_eq_D0Truncated_of_coeff_bound N f hf, D0_eq_D0Truncated_of_coeff_bound N g hg]
  exact D0Truncated_star_adjoint N f g

theorem D0Homogeneous_eq_D0 (n : ℕ) (f : homogeneousSubmodule RationalFunction n) :
    (D0Homogeneous n f).val = D0 f.val := by
  rw [D0Homogeneous_coe, D0_eq_D0Truncated f.property]

theorem macdonaldD_commutator_powerSum (k : ℤ) (j : ℕ+) (f : Symmetric) :
    macdonaldD k (powerSum RationalFunction j * f) - powerSum RationalFunction j * macdonaldD k f =
      plethysticDenominator j • macdonaldD (k + j) f :=
  vertexOperator_commutator_powerSum RationalFunction denominatorUnit k j f

theorem macdonaldD_commutator_divideM_powerSum (k : ℤ) (j : ℕ+) (f : Symmetric) :
    macdonaldD k (divideM (powerSum RationalFunction j) * f) -
      divideM (powerSum RationalFunction j) * macdonaldD k f = macdonaldD (k + j) f := by
  rw [divideM_powerSum, smul_mul_assoc, map_smul, smul_mul_assoc, ← smul_sub,
    macdonaldD_commutator_powerSum, smul_smul,
    inv_mul_cancel₀ (plethysticDenominator_ne_zero j), one_smul]

theorem macdonaldD_commutator_elementary_one (k : ℤ) (f : Symmetric) :
    macdonaldD k (elementary RationalFunction 1 * f) - elementary RationalFunction 1 * macdonaldD k f =
      M • macdonaldD (k + 1) f := by
  have h := macdonaldD_commutator_powerSum k 1 f
  simpa only [powerSum_one, plethysticDenominator, PNat.val_ofNat, pow_one, M,
    PNat.one_coe, Nat.cast_one] using h

end LeanSF.CoefficientField
