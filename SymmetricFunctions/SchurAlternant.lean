module

public import SymmetricFunctions.CompleteAlternant
public import SymmetricFunctions.JacobiTrudiPadding

/-! The actual finite-alphabet bialternant identity for stable Jacobi–Trudi Schur functions. -/

@[expose] public section

namespace LeanSF

def partitionAlternantExponent {n : ℕ} (μ : Nat.Partition n) (N : ℕ) (i : Fin N) : ℕ :=
  partitionPaddedRow μ i + (i.rev : ℕ)

theorem partitionAlternantExponent_strictAnti {n : ℕ} (μ : Nat.Partition n) (N : ℕ) :
    StrictAnti (partitionAlternantExponent μ N) := by
  intro i j hij
  exact Nat.add_lt_add_of_le_of_lt
    (partitionPaddedRow_antitone μ (show (i : ℕ) ≤ (j : ℕ) from hij.le))
    (show (j.rev : ℕ) < (i.rev : ℕ) from Fin.rev_strictAnti hij)

theorem partitionAlternantExponent_injective {n N : ℕ} (μ ν : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) (hν : partitionLength ν ≤ N)
    (h : partitionAlternantExponent μ N = partitionAlternantExponent ν N) : μ = ν := by
  apply partitionPaddedRow_injective μ ν hμ hν
  intro i
  exact Nat.add_right_cancel (congrFun h i)

theorem partitionAlternantExponent_sub_rev {n : ℕ} (μ : Nat.Partition n) (N : ℕ)
    (i j : Fin N) :
    (partitionAlternantExponent μ N i : ℤ) - (j.rev : ℕ) =
      (partitionPaddedRow μ i : ℤ) - (i : ℕ) + (j : ℕ) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [partitionAlternantExponent, Fin.rev, Fin.val_mk, Nat.cast_add]
  omega

namespace SymmetricFunction

noncomputable def staircaseAlternant (R : Type*) [CommRing R] (N : ℕ) :
    MvPolynomial (Fin N) R :=
  (AlphabetSeries.powerAlternantMatrix (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R)
    (fun i => (i.rev : ℕ))).det

noncomputable def schurAlternant (R : Type*) [CommRing R] (N : ℕ)
    {n : ℕ} (μ : Nat.Partition n) : MvPolynomial (Fin N) R :=
  (AlphabetSeries.powerAlternantMatrix (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R)
    (partitionAlternantExponent μ N)).det

theorem specialize_det_jacobiTrudiMatrixAt (R : Type*) [CommRing R]
    {n : ℕ} (μ : Nat.Partition n) (N : ℕ) :
    (specialize R N (jacobiTrudiMatrixAt R μ N).det).val =
      (AlphabetSeries.completeAlternantMatrix
        (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R)
        (partitionAlternantExponent μ N)).det := by
  let φ : SymmetricFunction R →ₐ[R] MvPolynomial (Fin N) R :=
    (MvPolynomial.symmetricSubalgebra (Fin N) R).val.comp (specialize R N)
  change φ (jacobiTrudiMatrixAt R μ N).det = _
  rw [AlgHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change (specialize R N (completeInt R
    ((partitionPaddedRow μ i : ℤ) - (i : ℕ) + (j : ℕ)))).val =
      AlphabetSeries.completeSumInt _
        ((partitionAlternantExponent μ N i : ℤ) - (j.rev : ℕ))
  rw [partitionAlternantExponent_sub_rev, specialize_completeInt]
  unfold AlphabetSeries.completeSumInt
  split_ifs
  · exact (AlphabetSeries.completeSum_X R (Fin N) _).symm
  · rfl

theorem specialize_schur_mul_staircaseAlternant (R : Type*) [CommRing R]
    {n : ℕ} (μ : Nat.Partition n) (N : ℕ) (hN : partitionLength μ ≤ N) :
    (specialize R N (schur R μ)).val * staircaseAlternant R N = schurAlternant R N μ := by
  rw [← det_jacobiTrudiMatrixAt R μ N hN, specialize_det_jacobiTrudiMatrixAt]
  exact AlphabetSeries.det_completeAlternantMatrix_mul_staircase _ _

theorem finiteSchur_mul_staircaseAlternant (R : Type*) [CommRing R]
    {n : ℕ} (μ : Nat.Partition n) (N : ℕ) (hN : partitionLength μ ≤ N) :
    finiteSchur R N μ * staircaseAlternant R N = schurAlternant R N μ := by
  rw [← specialize_schur]
  exact specialize_schur_mul_staircaseAlternant R μ N hN

end SymmetricFunction
end LeanSF
