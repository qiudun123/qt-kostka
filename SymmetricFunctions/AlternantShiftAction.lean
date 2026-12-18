module

public import SymmetricFunctions.VariableRescaleMonomials
public import SymmetricFunctions.AlternantCoefficients
public import SymmetricFunctions.SchurAlternant

/-! Summed actual one-variable shifts act by the exponent power sum on every genuine finite alternant. -/

@[expose] public section

namespace LeanSF.AlphabetSeries

open FiniteKernel

theorem summedVariableRescale_powerAlternant (R : Type*) [CommRing R]
    {N : ℕ} (a : R) (r : Fin N → ℕ) :
    summedVariableRescale R (Fin N) a
      (powerAlternantMatrix (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R) r).det =
      (∑ i : Fin N, a ^ r i) •
        (powerAlternantMatrix (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R) r).det := by
  classical
  rw [powerAlternant_det_eq_sum, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [map_smul, summedVariableRescale_monomial]
  simp only [alphabetExponent_apply, smul_smul]
  have h : ∑ i : Fin N, a ^ r (σ i) = ∑ i : Fin N, a ^ r i :=
    Equiv.sum_comp σ (fun i => a ^ r i)
  rw [h, mul_comm]

end LeanSF.AlphabetSeries

namespace LeanSF.SymmetricFunction

open FiniteKernel

theorem summedVariableRescale_schurAlternant (R : Type*) [CommRing R]
    {n : ℕ} (μ : Nat.Partition n) (N : ℕ) (a : R) :
    summedVariableRescale R (Fin N) a (schurAlternant R N μ) =
      (∑ i : Fin N, a ^ partitionAlternantExponent μ N i) • schurAlternant R N μ :=
  AlphabetSeries.summedVariableRescale_powerAlternant R a (partitionAlternantExponent μ N)

theorem summedVariableRescale_staircaseAlternant (R : Type*) [CommRing R]
    (N : ℕ) (a : R) :
    summedVariableRescale R (Fin N) a (staircaseAlternant R N) =
      (∑ i : Fin N, a ^ (i : ℕ)) • staircaseAlternant R N := by
  have h := AlphabetSeries.summedVariableRescale_powerAlternant R a (fun i : Fin N => (i.rev : ℕ))
  have hs : ∑ i : Fin N, a ^ (i.rev : ℕ) = ∑ i : Fin N, a ^ (i : ℕ) :=
    Equiv.sum_comp Fin.revPerm (fun i => a ^ (i : ℕ))
  rw [hs] at h
  exact h

end LeanSF.SymmetricFunction
