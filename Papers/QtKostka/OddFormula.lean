module

public import Papers.QtKostka.HHL

/-!
# The odd filling rule and nonnegative coefficients

Extract a coordinate in the actual Schur basis. The states selected
by the parity test furnish a natural polynomial in two variables.
Evaluation takes place in that polynomial before entering the fraction field.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n} {μ ν : Nat.Partition n}

/-- Theorem 1.1 with the original odd-incidence rule and both actual statistics. -/
def OddFormula : Prop :=
  ∀ (n : ℕ) (lam μ : Nat.Partition n),
    modifiedKostka lam μ =
      ∑ w ∈ oddWords lam μ, q ^ inversion μ w.val * t ^ majorIndex μ w.val

/-- Equation (3) for arbitrary shapes of the same degree. -/
theorem oddFormula : OddFormula := by
  intro n lam μ
  rw [modifiedKostka, ← fillingFunction_eq_basis, fillingFunction_repr]

/-- The explicit natural polynomial has precisely the required image. -/
theorem oddPolynomial_spec (lam μ : Nat.Partition n) :
    naturalParameterEmbedding (oddPolynomial lam μ) = modifiedKostka lam μ := by
  rw [naturalParameterEmbedding_oddPolynomial, fillingFunction_eq_basis, modifiedKostka]

/-- Corollary 1.2 using the faithful polynomial embedding in the two parameters. -/
def KostkaPositivity : Prop :=
  ∀ (n : ℕ) (lam μ : Nat.Partition n),
    ∃! p : NaturalParameterPolynomial, naturalParameterEmbedding p = modifiedKostka lam μ

/-- The odd polynomial witnesses positivity, and the embedding gives uniqueness. -/
theorem kostkaPositivity : KostkaPositivity := by
  intro n lam μ
  refine ⟨oddPolynomial lam μ,oddPolynomial_spec lam μ,?_⟩
  intro p hp
  exact naturalParameterEmbedding_injective (hp.trans (oddPolynomial_spec lam μ).symm)

/-- Any natural polynomial representing the coordinate takes the stated value at (1,1). -/
theorem modifiedKostka_at_one (lam μ : Nat.Partition n) (p : NaturalParameterPolynomial)
    (h : naturalParameterEmbedding p = modifiedKostka lam μ) :
    MvPolynomial.eval (fun _ => (1 : ℕ)) p = Fintype.card (SYT lam) := by
  rw [naturalParameterEmbedding_injective (h.trans (oddPolynomial_spec lam μ).symm),
    oddPolynomial_at_one]

end LeanSF.QtKostka
