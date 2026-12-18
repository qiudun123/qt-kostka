module

public import Papers.QtKostka.PositiveReading

/-!
# The signed sum with the two weights separated

Keep the underlying word fixed and sum over its sign assignments.
The standardization of a signed word supplies both of its statistics.
Every monomial in this expression has the original unsigned content.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField FundamentalWords FundamentalPolynomials
open SignedAlphabet FundamentalShuffle FundamentalSymmetricCompatibility
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {A : Type}

/-- The permutation ranks of the marked letters in the selected order. -/
noncomputable def markedRank [LinearOrder A] (e : Fin k × Bool ≃ A) (w : Fin n → Fin k)
    (b : Fin n → Bool) : StandardWord n :=
  signedRank (fun j => markLetter e (w j, b j))

/-- The scalar weight of one signing before collecting its monomial. -/
noncomputable def markedScalar [LinearOrder A] (i : Fin 2) (e : Fin k × Bool ≃ A)
    (μ : Nat.Partition n) (w : Fin n → Fin k) (b : Fin n → Bool) : RationalFunction :=
  fillingWeight q t μ (markedRank e w b) * ∏ j, signFactor i (b j)

/-- The coefficient contributed by all sign choices on one underlying word. -/
noncomputable def signingSum [LinearOrder A] (i : Fin 2) (e : Fin k × Bool ≃ A)
    (μ : Nat.Partition n) (w : Fin n → Fin k) : RationalFunction :=
  ∑ b, markedScalar i e μ w b

/-- The actual virtual specialization is the sum over sign-marked letters. -/
theorem difference_marked [LinearOrder A] [Fintype A] (i : Fin 2) (e : Fin k × Bool ≃ A)
    (μ : Nat.Partition n) (hk : n ≤ k) :
    readDifference k i (fillingFunction q t μ).val =
      ∑ v : Fin n → Fin k × Bool, fillingWeight q t μ (signedRank (markLetter e ∘ v)) •
        ∏ j, MvPolynomial.C (signFactor i (v j).2) * MvPolynomial.X (v j).1 := by
  let _ := SignedAlphabet.fintype A
  rw [← orderedRealize_eq_difference i e hk _ _ (ordinaryRealize_fillingCuts μ k),
    orderedRealize_fillingCuts]
  symm
  let emb : (Fin n → Fin k × Bool) → (Fin n → Letter A) := fun v => markLetter e ∘ v
  apply Fintype.sum_of_injective emb (fun _ _ h => funext fun j => markLetter_injective e (congrFun h j))
  · intro v hv
    obtain ⟨j,hj⟩ := exists_unmarked e v hv
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (markWeight_outside i e _ hj), smul_zero]
  · intro v
    simp only [emb, Function.comp_apply, markWeight_apply]

/-- Separate the two independent choices and collect by unsigned word. -/
theorem difference_signingSum [LinearOrder A] [Fintype A] (i : Fin 2) (e : Fin k × Bool ≃ A)
    (μ : Nat.Partition n) (hk : n ≤ k) :
    readDifference k i (fillingFunction q t μ).val =
      ∑ w : Fin n → Fin k, signingSum i e μ w • ∏ j, MvPolynomial.X (w j) := by
  let E := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin k) (fun _ => Bool)
  rw [difference_marked i e μ hk, ← E.symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  rw [signingSum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro b _
  change fillingWeight q t μ (markedRank e w b) •
      (∏ j, MvPolynomial.C (signFactor i (b j)) * MvPolynomial.X (w j)) = _
  rw [Finset.prod_mul_distrib, ← map_prod, markedScalar, mul_smul,
    Algebra.smul_def (∏ j, signFactor i (b j)), MvPolynomial.algebraMap_eq]

end LeanSF.QtKostka
