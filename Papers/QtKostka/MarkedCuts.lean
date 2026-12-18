module

public import Papers.QtKostka.MarkPower

/-!
# Common cut expansions for the ordinary and signed tests

On the two finite alphabets keep the very same cut vector.
Multiplication uses the weighted shuffle. Power sums supply the
generators, including the empty product as a separate base case.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField FundamentalWords FundamentalPolynomials
open SignedAlphabet FundamentalShuffle FundamentalSymmetricCompatibility
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {A : Type} [Fintype A] [LinearOrder A]

/-- Evaluation in the ordinary polynomial algebra, forgetting the symmetry proof. -/
noncomputable def readAlphabet (k : ℕ) :
    Symmetric →ₐ[RationalFunction] MvPolynomial (Fin k) RationalFunction :=
  (MvPolynomial.symmetricSubalgebra (Fin k) RationalFunction).val.comp
    (specialize RationalFunction k)

/-- Evaluation at the signed difference alphabet, before any use of the filling rule. -/
noncomputable def readDifference (k : ℕ) (i : Fin 2) :
    Symmetric →ₐ[RationalFunction] MvPolynomial (Fin k) RationalFunction :=
  (readAlphabet k).comp
    ((negativeAlphabet RationalFunction).comp (oneMinusParameter i).toAlgHom)

/-- The two ordered evaluations admit a common choice of cut coefficients. -/
def MarkedCuts (i : Fin 2) (e : Fin k × Bool ≃ A) (n : ℕ) (f : Symmetric) : Prop :=
  ∃ c : Cuts n → RationalFunction, ordinaryRealize k n c = readAlphabet k f ∧
    orderedRealize (markWeight i e) n c = readDifference k i f

/-- The empty word, with no cut, has product one. -/
theorem markedCuts_one (i : Fin 2) (e : Fin k × Bool ≃ A) : MarkedCuts i e 0 1 := by
  refine ⟨Pi.single ∅ 1, ?_, ?_⟩
  · rw [map_one]
    exact (ordinaryRealizeOver_single RationalFunction 0 k ∅).trans
      (fundamental_degree_zero RationalFunction k ∅)
  · rw [map_one, orderedRealize_single]
    let _ := SignedAlphabet.fintype A
    simp [weightedFundamental, IsSigned, Monotone]

/-- Common cut expansions are closed under multiplication. -/
theorem MarkedCuts.mul {i : Fin 2} {e : Fin k × Bool ≃ A} {m : ℕ} {f g : Symmetric}
    (hf : MarkedCuts i e m f) (hg : MarkedCuts i e n g) :
    MarkedCuts i e (m+n) (f*g) := by
  obtain ⟨c,hc,hc'⟩ := hf
  obtain ⟨d,hd,hd'⟩ := hg
  refine ⟨shuffleCoefficients RationalFunction c d, ?_, ?_⟩
  · rw [map_mul, ← hc, ← hd]
    exact ordinaryRealizeOver_shuffleCoefficients RationalFunction k c d
  · rw [orderedRealize_shuffle, hc', hd', map_mul]

/-- Each power sum has the required realization on both alphabets. -/
theorem markedCuts_power (i : Fin 2) (e : Fin k × Bool ≃ A) (r : ℕ+) :
    MarkedCuts i e r (powerSum RationalFunction r) := by
  refine ⟨alternatingCoefficients RationalFunction r, ?_, ?_⟩
  · exact (ordinaryRealizeOver_alternating RationalFunction k r r.property).trans
      (specialize_powerSum RationalFunction k r).symm
  · change _ = readAlphabet k (differenceTest i (powerSum RationalFunction r))
    rw [differenceTest_powerSum, map_smul, marked_power_sum]
    exact congrArg (fun p : MvPolynomial (Fin k) RationalFunction =>
      (parameter i ^ (r : ℕ) - 1) • p) (specialize_powerSum RationalFunction k r).symm

end LeanSF.QtKostka
