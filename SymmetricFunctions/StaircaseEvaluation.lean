module

public import SymmetricFunctions.SchurAlternant
public import SymmetricFunctions.AlternantCoefficients
public import Mathlib.LinearAlgebra.Vandermonde

/-! Genuine alternants commute with evaluation; staircase determinants at distinct nodes are nonzero, with no sign convention left implicit. -/

@[expose] public section

namespace LeanSF.AlphabetSeries

theorem aeval_powerAlternant {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {N : ℕ} (u : Fin N → S) (r : Fin N → ℕ) :
    MvPolynomial.aeval u
      (powerAlternantMatrix (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R) r).det =
      (powerAlternantMatrix u r).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, powerAlternantMatrix, map_pow, MvPolynomial.aeval_X]

theorem staircaseDet_ne_zero {R : Type*} [CommRing R] [IsDomain R] {N : ℕ}
    (u : Fin N → R) (hu : Function.Injective u) :
    (powerAlternantMatrix u (fun j : Fin N => (j.rev : ℕ))).det ≠ 0 := by
  have hm : Matrix.vandermonde u =
      (powerAlternantMatrix u (fun j : Fin N => (j.rev : ℕ))).transpose.submatrix id Fin.revPerm := by
    ext i j
    simp only [Matrix.vandermonde_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
      powerAlternantMatrix, id_eq, Fin.revPerm_apply, Fin.rev_rev]
  intro hz
  have h := congrArg Matrix.det hm
  rw [Matrix.det_permute', Matrix.det_transpose, hz, mul_zero] at h
  exact (Matrix.det_vandermonde_ne_zero_iff.mpr hu) h

theorem powerAlternant_ne_zero (R : Type*) [CommRing R] [Nontrivial R]
    {N : ℕ} (r : Fin N → ℕ) (hr : StrictAnti r) :
    (powerAlternantMatrix (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R) r).det ≠ 0 := by
  have h := coeff_powerAlternant_strictAnti R r r hr hr
  rw [ite_eq_left rfl] at h
  intro hz
  rw [hz, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
  exact zero_ne_one h

end LeanSF.AlphabetSeries

namespace LeanSF.SymmetricFunction

theorem aeval_staircaseAlternant {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {N : ℕ} (u : Fin N → S) :
    MvPolynomial.aeval u (staircaseAlternant R N) =
      (AlphabetSeries.powerAlternantMatrix u (fun j : Fin N => (j.rev : ℕ))).det :=
  AlphabetSeries.aeval_powerAlternant u _

theorem aeval_staircaseAlternant_ne_zero {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] {N : ℕ} (u : Fin N → S) (hu : Function.Injective u) :
    MvPolynomial.aeval u (staircaseAlternant R N) ≠ 0 := by
  rw [aeval_staircaseAlternant]
  exact AlphabetSeries.staircaseDet_ne_zero u hu

theorem schurAlternant_ne_zero (R : Type*) [CommRing R] [Nontrivial R]
    {n : ℕ} (μ : Nat.Partition n) (N : ℕ) : schurAlternant R N μ ≠ 0 :=
  AlphabetSeries.powerAlternant_ne_zero R _ (partitionAlternantExponent_strictAnti μ N)

end LeanSF.SymmetricFunction
