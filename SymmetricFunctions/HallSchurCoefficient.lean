module

public import SymmetricFunctions.HallDuality
public import SymmetricFunctions.SchurAlternant
public import SymmetricFunctions.AlternantCoefficients

/-! Hall pairing with a Schur determinant is an actual alternant coefficient. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem hallForm_completeInt_finprod (R : Type*) [CommRing R] [Algebra ℚ R]
    {N : ℕ} (r s : Fin N → ℕ) (f : SymmetricFunction R) :
    hallForm R (∏ i, completeInt R ((r i : ℤ) - s i)) f =
      ((specialize R N f).val * MvPolynomial.monomial (alphabetExponent s) 1).coeff
        (alphabetExponent r) := by
  classical
  by_cases h : ∀ i, s i ≤ r i
  · have hle : alphabetExponent s ≤ alphabetExponent r := h
    have hp : (∏ i, completeInt R ((r i : ℤ) - s i)) =
        ∏ i, complete R ((alphabetExponent r - alphabetExponent s) i) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← Int.ofNat_sub (h i), completeInt_natCast]
      rfl
    rw [hp, hallForm_complete_finprod, MvPolynomial.coeff_mul_monomial',
      ite_eq_left hle, mul_one]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hle : ¬alphabetExponent s ≤ alphabetExponent r := fun hh => hi (hh i)
    have hp : (∏ i, completeInt R ((r i : ℤ) - s i)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact completeInt_of_neg R (by omega)
    rw [hp, map_zero, LinearMap.zero_apply, MvPolynomial.coeff_mul_monomial', ite_eq_right hle]

theorem det_jacobiTrudiMatrixAt_eq_alternant_sum (R : Type*) [CommRing R]
    {n : ℕ} (μ : Nat.Partition n) (N : ℕ) :
    (jacobiTrudiMatrixAt R μ N).det =
      ∑ σ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤ) : R) •
        ∏ i, completeInt R ((partitionAlternantExponent μ N i : ℤ) - ((σ i).rev : ℕ))) := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply, jacobiTrudiMatrixAt, partitionAlternantExponent_sub_rev]
  apply Finset.sum_congr rfl
  intro σ _
  change (((Equiv.Perm.sign σ : ℤ) : SymmetricFunction R) * _) = _
  rw [Algebra.smul_def]
  congr 1

theorem hallForm_schur_eq_alternant_coefficient (R : Type*) [CommRing R] [Algebra ℚ R]
    {n : ℕ} (μ : Nat.Partition n) (N : ℕ) (hN : partitionLength μ ≤ N)
    (f : SymmetricFunction R) :
    hallForm R (schur R μ) f =
      ((specialize R N f).val * staircaseAlternant R N).coeff
        (alphabetExponent (partitionAlternantExponent μ N)) := by
  classical
  rw [← det_jacobiTrudiMatrixAt R μ N hN, det_jacobiTrudiMatrixAt_eq_alternant_sum,
    staircaseAlternant, AlphabetSeries.powerAlternant_det_eq_sum]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.mul_sum, mul_smul_comm, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  exact hallForm_completeInt_finprod R (partitionAlternantExponent μ N)
    (fun i => ((σ i).rev : ℕ)) f

end LeanSF.SymmetricFunction
