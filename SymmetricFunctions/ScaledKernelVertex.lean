module

public import SymmetricFunctions.PowerScaleTranslation
public import SymmetricFunctions.DirectVertexOperator
public import SymmetricFunctions.PowerScaleBaseChange

/-! Genuine scaled-kernel vertex modes over arbitrary weights, with denominator-free intertwining and actual unit conjugacy. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def scaledKernelVertex (R : Type*) [CommRing R] [Algebra ℚ R]
    (a b : ℕ+ → R) (k : ℤ) : SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  (polynomialCoefficientContract R (SymmetricFunction R)
    (fun r => powerScale R a (signedElementaryInt R (k + r)))).comp
    (directAddWeightedAlphabet R b).toLinearMap

theorem scaledKernelVertex_apply (R : Type*) [CommRing R] [Algebra ℚ R]
    (a b : ℕ+ → R) (k : ℤ) (f : SymmetricFunction R) :
    scaledKernelVertex R a b k f = polynomialCoefficientContract R (SymmetricFunction R)
      (fun r => powerScale R a (signedElementaryInt R (k + r)))
      (directAddWeightedAlphabet R b f) := rfl

theorem scaledKernelVertex_one (R : Type*) [CommRing R] [Algebra ℚ R]
    (a b : ℕ+ → R) (k : ℤ) :
    scaledKernelVertex R a b k 1 = powerScale R a (signedElementaryInt R k) := by
  rw [scaledKernelVertex_apply, map_one, polynomialCoefficientContract_one, Nat.cast_zero, add_zero]

theorem scaledKernelVertex_identity (R : Type*) [CommRing R] [Algebra ℚ R]
    (b : ℕ+ → R) (k : ℤ) : scaledKernelVertex R (fun _ => 1) b k = directVertexOperator R b k := by
  apply LinearMap.ext
  intro f
  rw [scaledKernelVertex_apply, powerScale_one, directVertexOperator_apply]
  rfl

theorem powerScale_directVertexOperator (R : Type*) [CommRing R] [Algebra ℚ R]
    (a b : ℕ+ → R) (k : ℤ) (f : SymmetricFunction R) :
    powerScale R a (directVertexOperator R (fun j => a j * b j) k f) =
      scaledKernelVertex R a b k (powerScale R a f) := by
  rw [directVertexOperator_apply, polynomialCoefficientContract_map,
    powerScale_directAddWeightedAlphabet, scaledKernelVertex_apply]

theorem scaledKernelVertex_conjugate (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (b : ℕ+ → R) (k : ℤ) (f : SymmetricFunction R) :
    scaledKernelVertex R (fun j => (a j : R)) b k f =
      powerScaleEquiv R a (directVertexOperator R (fun j => (a j : R) * b j) k
        ((powerScaleEquiv R a).symm f)) := by
  have h := powerScale_directVertexOperator R (fun j => (a j : R)) b k
    ((powerScaleEquiv R a).symm f)
  change powerScaleEquiv R a (directVertexOperator R (fun j => (a j : R) * b j) k
    ((powerScaleEquiv R a).symm f)) =
    scaledKernelVertex R (fun j => (a j : R)) b k
      (powerScaleEquiv R a ((powerScaleEquiv R a).symm f)) at h
  simpa only [AlgEquiv.apply_symm_apply] using h.symm

theorem coefficientBaseChange_scaledKernelVertex (R S : Type*)
    [CommRing R] [CommRing S] [Algebra R S] [Algebra ℚ R] [Algebra ℚ S]
    (a b : ℕ+ → R) (k : ℤ) (f : SymmetricFunction R) :
    coefficientBaseChange R S (scaledKernelVertex R a b k f) =
      scaledKernelVertex S (fun j => algebraMap R S (a j)) (fun j => algebraMap R S (b j)) k
        (coefficientBaseChange R S f) := by
  rw [scaledKernelVertex_apply, polynomialCoefficientContract_map,
    coefficientBaseChange_directAddWeightedAlphabet, scaledKernelVertex_apply]
  rw [polynomialCoefficientContract_eq_sum R (SymmetricFunction S),
    polynomialCoefficientContract_eq_sum S (SymmetricFunction S)]
  apply Finset.sum_congr rfl
  intro r _
  rw [coefficientBaseChange_powerScale, coefficientBaseChange_signedElementaryInt]

end LeanSF.SymmetricFunction
