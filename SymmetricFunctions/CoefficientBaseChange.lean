module

public import SymmetricFunctions.Coefficients
public import SymmetricFunctions.PowerSum
public import SymmetricFunctions.Complete

/-! Actual coefficient embeddings as algebra maps, with semilinear scalar and generator semantics. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def coefficientBaseChange (R S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] :
    SymmetricFunction R →ₐ[R] SymmetricFunction S :=
  MvPolynomial.mapAlgHom (Algebra.ofId R S)

@[simp] theorem coefficientBaseChange_apply (R S : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] (f : SymmetricFunction R) :
    coefficientBaseChange R S f = mapCoefficients (algebraMap R S) f := rfl

@[simp] theorem coefficientBaseChange_C (R S : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] (r : R) :
    coefficientBaseChange R S (MvPolynomial.C r) = MvPolynomial.C (algebraMap R S r) :=
  MvPolynomial.map_C _ _

@[simp] theorem coefficientBaseChange_elementary (R S : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] (n : ℕ) :
    coefficientBaseChange R S (elementary R n) = elementary S n :=
  mapCoefficients_elementary (algebraMap R S) n

@[simp] theorem coefficientBaseChange_powerSum (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ+) :
    coefficientBaseChange R S (powerSum R n) = powerSum S n :=
  mapCoefficients_powerSum (algebraMap R S) n

@[simp] theorem coefficientBaseChange_complete (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) :
    coefficientBaseChange R S (complete R n) = complete S n :=
  mapCoefficients_complete (algebraMap R S) n

theorem coefficientBaseChange_smul (R S : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] (r : R) (f : SymmetricFunction R) :
    coefficientBaseChange R S (r • f) = algebraMap R S r • coefficientBaseChange R S f := by
  rw [Algebra.smul_def, map_mul]
  change MvPolynomial.map (algebraMap R S) (MvPolynomial.C r) * coefficientBaseChange R S f = _
  rw [MvPolynomial.map_C]
  exact MvPolynomial.C_mul'

theorem coefficientBaseChange_injective (R S : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] (h : Function.Injective (algebraMap R S)) :
    Function.Injective (coefficientBaseChange R S) := MvPolynomial.map_injective _ h

noncomputable def coefficientWeights (R S : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] (a : ℕ+ → Rˣ) : ℕ+ → Sˣ :=
  fun n => Units.map (algebraMap R S).toMonoidHom (a n)

end LeanSF.SymmetricFunction
