module

public import SymmetricFunctions.DirectWeightedAlphabet
public import SymmetricFunctions.VertexBaseChange

/-! Actual integer vertex modes over arbitrary power weights, compatible with the original unit modes and with coefficient specialization. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def directVertexOperator (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → R) (k : ℤ) : SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  (polynomialCoefficientContract R (SymmetricFunction R)
    (fun r => signedElementaryInt R (k + r))).comp (directAddWeightedAlphabet R a).toLinearMap

theorem directVertexOperator_apply (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → R) (k : ℤ) (f : SymmetricFunction R) :
    directVertexOperator R a k f = polynomialCoefficientContract R (SymmetricFunction R)
      (fun r => signedElementaryInt R (k + r)) (directAddWeightedAlphabet R a f) := rfl

theorem directVertexOperator_units (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (k : ℤ) :
    directVertexOperator R (fun j => (a j : R)) k = vertexOperator R a k := by
  rw [directVertexOperator, directAddWeightedAlphabet_units, vertexOperator]

theorem directVertexOperator_one (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → R) (k : ℤ) : directVertexOperator R a k 1 = signedElementaryInt R k := by
  rw [directVertexOperator_apply, map_one, polynomialCoefficientContract_one, Nat.cast_zero, add_zero]

theorem coefficientBaseChange_directVertexOperator (R S : Type*)
    [CommRing R] [CommRing S] [Algebra R S] [Algebra ℚ R] [Algebra ℚ S]
    (a : ℕ+ → R) (k : ℤ) (f : SymmetricFunction R) :
    coefficientBaseChange R S (directVertexOperator R a k f) =
      directVertexOperator S (fun j => algebraMap R S (a j)) k (coefficientBaseChange R S f) := by
  rw [directVertexOperator_apply, polynomialCoefficientContract_map,
    coefficientBaseChange_directAddWeightedAlphabet, directVertexOperator_apply]
  rw [polynomialCoefficientContract_eq_sum R (SymmetricFunction S),
    polynomialCoefficientContract_eq_sum S (SymmetricFunction S)]
  apply Finset.sum_congr rfl
  intro r _
  rw [coefficientBaseChange_signedElementaryInt]

end LeanSF.SymmetricFunction
