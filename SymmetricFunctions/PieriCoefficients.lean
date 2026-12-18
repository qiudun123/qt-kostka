module

public import SymmetricFunctions.PieriInterlacing
public import SymmetricFunctions.SchurHall
public import SymmetricFunctions.AddOneComplete

/-!
# Complete functions against shifted alternants

The one-letter coproduct computes the pairing against a product of
complete functions. The terms in an alternant then give precisely
the signed permutation expansion of the threshold matrix.
-/

@[expose] public section

namespace LeanSF.SymmetricFunction

variable (R : Type*) [CommRing R] [Algebra ℚ R] {N : ℕ}

/-- Every monomial of the prescribed total degree occurs in a complete function with
coefficient one, in Hall dual coordinates. -/
theorem hallForm_complete_prod_complete (d : Fin N → ℕ) (s : Finset (Fin N)) :
    hallForm R (∏ i ∈ s, complete R (d i)) (complete R (∑ i ∈ s, d i)) = 1 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, complete_zero, hallForm_right_one, map_one,
      MvPolynomial.coeff_one, ite_eq_left rfl]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, perp_adjoint,
      perp_complete_eq_addOneCoefficient, coeff_addOneAlphabet_complete,
      ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, ih]

/-- A translated complete function contributes one exactly when all exponent
differences are nonnegative. -/
theorem coeff_complete_mul_monomial (a b : Fin N → ℕ) {r : ℕ}
    (h : (∑ i, a i) = (∑ i, b i) + r) :
    ((specialize R N (complete R r)).val *
      MvPolynomial.monomial (alphabetExponent b) 1).coeff (alphabetExponent a) =
        if ∀ i, b i ≤ a i then 1 else 0 := by
  rw [← hallForm_completeInt_finprod]
  by_cases hb : ∀ i, b i ≤ a i
  · have hd : (∑ i, (a i - b i)) = r := by
      rw [Finset.sum_tsub_distrib Finset.univ (fun i _ => hb i), h, Nat.add_sub_cancel_left]
    have hp : (∏ i, completeInt R ((a i : ℤ) - b i)) = ∏ i, complete R (a i - b i) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← Int.ofNat_sub (hb i), completeInt_natCast]
    rw [ite_eq_left hb, hp, ← hd]
    exact hallForm_complete_prod_complete R (fun i => a i - b i) _
  rw [ite_eq_right hb]
  obtain ⟨i,hi⟩ := not_forall.mp hb
  have hzero : (∏ i, completeInt R ((a i : ℤ) - b i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (completeInt_of_neg R (by omega))
  rw [hzero, map_zero, LinearMap.zero_apply]

/-- The coefficient in a complete function times a power alternant is a threshold determinant. -/
theorem coeff_complete_mul_powerAlternant (a b : Fin N → ℕ) {r : ℕ}
    (h : (∑ i, a i) = (∑ i, b i) + r) :
    ((specialize R N (complete R r)).val *
      (AlphabetSeries.powerAlternantMatrix
        (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R) b).det).coeff
        (alphabetExponent a) = (pieriMatrix R a b).det := by
  rw [AlphabetSeries.powerAlternant_det_eq_sum, ← Matrix.det_transpose (pieriMatrix R a b),
    Matrix.det_apply']
  simp only [Finset.mul_sum, mul_smul_comm, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    smul_eq_mul, Matrix.transpose_apply, pieriMatrix, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro σ _
  have he : (∑ i, a i) = (∑ i, b (σ i)) + r := by rw [Equiv.sum_comp σ b, h]
  rw [coeff_complete_mul_monomial R a (fun i => b (σ i)) he, Finset.prod_boole]
  simp only [Finset.mem_univ, forall_true_left]

end LeanSF.SymmetricFunction
