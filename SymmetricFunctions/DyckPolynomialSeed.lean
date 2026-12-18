module

public import SymmetricFunctions.DyckPolynomialLowering
public import SymmetricFunctions.ParameterVertexRows

/-! Iterated actual lowering of the signed marked product gives the actual single row. -/

@[expose] public section

namespace LeanSF.CoefficientField.DyckPolynomial

open SymmetricFunction

noncomputable def markedExponent (j : ℕ) : Fin j →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => 1)

@[simp] theorem markedExponent_apply (j : ℕ) (i : Fin j) : markedExponent j i = 1 :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun _ : Fin j => 1)) i

@[simp] theorem initialExponent_marked (j : ℕ) :
    initialExponent (markedExponent (j + 1)) = markedExponent j := by
  ext i
  simp only [initialExponent_apply, markedExponent_apply]

noncomputable def markedMonomial (j : ℕ) (f : Symmetric) : Level j :=
  MvPolynomial.monomial (markedExponent j) f

theorem markedMonomial_eq_product (j : ℕ) (f : Symmetric) :
    markedMonomial j f = MvPolynomial.C f * ∏ i : Fin j, MvPolynomial.X i := by
  classical
  have hs : (markedExponent j).support = Finset.univ := by
    ext i
    simp only [Finsupp.mem_support_iff, markedExponent_apply, Finset.mem_univ]
    exact iff_true_intro one_ne_zero
  rw [markedMonomial, MvPolynomial.monomial_eq]
  congr 1
  change (∏ i ∈ (markedExponent j).support, MvPolynomial.X i ^ markedExponent j i) = _
  simp only [hs, markedExponent_apply, pow_one]

theorem lower_markedMonomial (j : ℕ) (f : Symmetric) :
    lower j (markedMonomial (j + 1) f) = markedMonomial j (parameterD 0 1 f) := by
  rw [markedMonomial, lower_monomial, initialExponent_marked, markedExponent_apply,
    Nat.cast_one]
  rfl

noncomputable def lowerAll : (j : ℕ) → Level j →ₗ[RationalFunction] Symmetric
  | 0 => (MvPolynomial.lcoeff Symmetric 0).restrictScalars RationalFunction
  | j + 1 => (lowerAll j).comp (lower j)

theorem lowerAll_markedMonomial (j : ℕ) (f : Symmetric) :
    lowerAll j (markedMonomial j f) = (parameterD 0 1)^[j] f := by
  induction j generalizing f with
  | zero =>
    have hd : markedExponent 0 = 0 := by ext i; exact Fin.elim0 i
    change (MvPolynomial.monomial (markedExponent 0) f).coeff 0 = f
    rw [hd, MvPolynomial.coeff_monomial, ite_eq_left rfl]
  | succ j ih =>
    change lowerAll j (lower j (markedMonomial (j + 1) f)) = _
    rw [lower_markedMonomial, ih, Function.iterate_succ_apply]

theorem lowerAll_markedMonomial_row (j n : ℕ) :
    lowerAll j (markedMonomial j (modifiedMacdonald (Nat.Partition.indiscrete n))) =
      (-1 : RationalFunction) ^ j •
        modifiedMacdonald (Nat.Partition.indiscrete (n + j)) := by
  induction j generalizing n with
  | zero =>
    rw [lowerAll_markedMonomial, Function.iterate_zero_apply, pow_zero, one_smul,
      Nat.add_zero]
  | succ j ih =>
    change lowerAll j (lower j (markedMonomial (j + 1) _)) = _
    rw [lower_markedMonomial, parameterD_one_row]
    simp only [markedMonomial, map_neg]
    change -(lowerAll j (markedMonomial j
      (modifiedMacdonald (Nat.Partition.indiscrete (n + 1))))) = _
    rw [ih, pow_succ, mul_smul, neg_one_smul, smul_neg]
    rw [show n + 1 + j = n + (j + 1) by omega]

theorem lowerAll_seed (j : ℕ) :
    lowerAll j (markedMonomial j ((-1 : RationalFunction) ^ j • 1)) =
      modifiedMacdonald (Nat.Partition.indiscrete j) := by
  have h := lowerAll_markedMonomial_row j 0
  simp only [modifiedMacdonald_zero] at h
  have hm : markedMonomial j ((-1 : RationalFunction) ^ j • 1) =
      (-1 : RationalFunction) ^ j • markedMonomial j 1 := by
    exact ((MvPolynomial.monomial (markedExponent j)).restrictScalars RationalFunction).map_smul _ _
  rw [hm, map_smul]
  rw [h, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  rw [Nat.zero_add]

theorem lowerAll_signed_product (j : ℕ) :
    lowerAll j ((-1 : RationalFunction) ^ j • ∏ i : Fin j, MvPolynomial.X i) =
      modifiedMacdonald (Nat.Partition.indiscrete j) := by
  have hm : ∏ i : Fin j, MvPolynomial.X i = markedMonomial j 1 := by
    rw [markedMonomial_eq_product, map_one, one_mul]
  rw [hm]
  have hsmul : (-1 : RationalFunction) ^ j • markedMonomial j 1 =
      markedMonomial j ((-1 : RationalFunction) ^ j • 1) := by
    exact (((MvPolynomial.monomial (markedExponent j)).restrictScalars RationalFunction).map_smul _ _).symm
  rw [hsmul, lowerAll_seed]


end LeanSF.CoefficientField.DyckPolynomial
