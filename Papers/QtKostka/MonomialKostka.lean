module

public import Papers.QtKostka.OddFormula
public import Papers.QtKostka.AllTableaux

/-!
# Monomial coefficients before the selection of odd words

Reading the cells is an equivalence compatible with multiplicities.
For every finite alphabet, extract the coefficient of an arbitrary
exponent vector directly from both expansions of the same function.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ}

/-- Reading is reversible without any row or column restrictions. -/
noncomputable def readCells (μ : Nat.Partition n) (A : Type*) : (Cell μ → A) ≃ (Fin n → A) where
  toFun f := f ∘ reading μ
  invFun w := w ∘ (reading μ).symm
  left_inv f := by funext c; simp
  right_inv w := by funext i; simp

/-- Counting on cells or positions gives the same content, letter by letter. -/
theorem readCells_count (μ : Nat.Partition n) (f : Cell μ → Fin k) (a : Fin k) :
    (Finset.univ.filter fun c => f c = a).card =
      (Finset.univ.filter fun i => readCells μ _ f i = a).card := by
  rw [Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp (reading μ)
    (fun c => if f c = a then 1 else (0 : ℕ))]
  rfl

/-- Words of prescribed content are precisely the cell fillings of that content. -/
noncomputable def readContent (μ : Nat.Partition n) (α : Fin k → ℕ) :
    {f : Cell μ → Fin k // ∀ a, (Finset.univ.filter fun c => f c = a).card = α a} ≃
      ContentWords n α :=
  (readCells μ _).subtypeEquiv (fun f => by simp only [HasContent, readCells_count])

/-- Coefficient extraction in the full HHL sum, before imposing parity. -/
theorem hhl_monomial (μ : Nat.Partition n) (α : Fin k → ℕ) :
    (specialize RationalFunction k (modifiedMacdonald μ)).val.coeff (alphabetExponent α) =
      ∑ w : ContentWords n α, q ^ inversion μ w.val * t ^ majorIndex μ w.val := by
  rw [hhl, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_smul, prod_X_eq_monomial, MvPolynomial.coeff_monomial,
    smul_eq_mul, mul_ite, mul_one, mul_zero, wordExponent_eq_iff, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun w => by simp) (fun w => q ^ inversion μ w * t ^ majorIndex μ w)

/-- Every summand in the Schur expansion contributes with the ordinary
Kostka multiplicity of the requested content. -/
theorem hhl_schur_sum (μ : Nat.Partition n) (α : Fin k → ℕ) :
    (∑ w : ContentWords n α, q ^ inversion μ w.val * t ^ majorIndex μ w.val) =
      ∑ ρ : Nat.Partition n, modifiedKostka ρ μ * (kostkaCount ρ α : RationalFunction) := by
  rw [← hhl_monomial μ α, specialize_modifiedMacdonald_schur_expansion, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [MvPolynomial.coeff_smul, smul_eq_mul, ← specialize_schur]
  exact congrArg (modifiedKostka ρ μ * ·) (schur_coefficient_all RationalFunction ρ α)

end LeanSF.QtKostka
