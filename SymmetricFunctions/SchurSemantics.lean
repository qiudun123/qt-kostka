module

public import SymmetricFunctions.SchurBasis

/-!
# Stable and finite Schur functions

`finiteSchur R m μ` is the Jacobi--Trudi determinant in actual complete
polynomials in `m` ordinary letters.  `specialize_schur` identifies it with
the finite specialization of the stable `schur`; it is not a different
normalization.  The identification has no lower bound on the alphabet size.

The coefficient-change, symmetry, homogeneity, empty-partition and single-row
theorems give consumer-facing alternatives to unfolding the determinant.
-/

@[expose] public section

namespace LeanSF.SymmetricFunction

/-- Changing coefficient rings preserves the integer-indexed complete function, including its
negative-index zero convention. -/
theorem mapCoefficients_completeInt {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (k : ℤ) : mapCoefficients φ (completeInt R k) = completeInt S k := by
  by_cases hk : 0 ≤ k
  · rw [completeInt_of_nonneg R hk, completeInt_of_nonneg S hk, mapCoefficients_complete]
  · rw [completeInt_of_neg R (not_le.mp hk), completeInt_of_neg S (not_le.mp hk), map_zero]

/-- Schur functions commute with coefficient-ring homomorphisms because their Jacobi--Trudi
determinant is integral. -/
theorem mapCoefficients_schur {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {n : ℕ} (μ : Nat.Partition n) :
    mapCoefficients φ (schur R μ) = schur S μ := by
  rw [schur, schur, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  exact mapCoefficients_completeInt φ _

/-- The finite Schur polynomial `s_μ(x_0,...,x_(m-1))`, defined by the Jacobi--Trudi determinant of
finite complete polynomials. Negative complete indices give zero. -/
noncomputable def finiteSchur (R : Type*) [CommRing R] (m : ℕ) {n : ℕ} (μ : Nat.Partition n) :
    MvPolynomial (Fin m) R := Matrix.det (fun i j : Fin (partitionLength μ) =>
      let k : ℤ := (partitionRow μ i : ℤ) - (i : ℕ) + (j : ℕ)
      if 0 ≤ k then MvPolynomial.hsymm (Fin m) R k.toNat else 0)

/-- Finite specialization preserves the complete-function conventions at all integer indices: finite
`h_k` for nonnegative `k`, zero for negative `k`. -/
theorem specialize_completeInt (R : Type*) [CommRing R] (m : ℕ) (k : ℤ) :
    (specialize R m (completeInt R k)).val =
      if 0 ≤ k then MvPolynomial.hsymm (Fin m) R k.toNat else 0 := by
  by_cases hk : 0 ≤ k
  · rw [completeInt_of_nonneg R hk, ite_eq_left hk, specialize_complete]
  · rw [completeInt_of_neg R (not_le.mp hk), ite_eq_right hk, map_zero]
    rfl

/-- The finite Jacobi--Trudi polynomial is exactly the specialization of stable `s_μ`, after
forgetting the symmetric-subalgebra proof. This holds even in small or empty alphabets. -/
theorem specialize_schur (R : Type*) [CommRing R] (m : ℕ) {n : ℕ} (μ : Nat.Partition n) :
    (specialize R m (schur R μ)).val = finiteSchur R m μ := by
  let f : SymmetricFunction R →ₐ[R] MvPolynomial (Fin m) R :=
    (MvPolynomial.symmetricSubalgebra (Fin m) R).val.comp (specialize R m)
  change f (schur R μ) = finiteSchur R m μ
  rw [schur, AlgHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  exact specialize_completeInt R m _

/-- The finite Jacobi--Trudi polynomial is invariant under permutations of its ordinary alphabet
letters. -/
theorem finiteSchur_isSymmetric (R : Type*) [CommRing R] (m : ℕ) {n : ℕ} (μ : Nat.Partition n) :
    (finiteSchur R m μ).IsSymmetric := by
  rw [← specialize_schur]
  exact (specialize R m (schur R μ)).property

/-- For a partition of `n`, the finite Schur polynomial is homogeneous of degree `n`, including when
it vanishes in a small alphabet. -/
theorem finiteSchur_isHomogeneous (R : Type*) [CommRing R] (m : ℕ) {n : ℕ} (μ : Nat.Partition n) :
    (finiteSchur R m μ).IsHomogeneous n := by
  rw [← specialize_schur]
  exact specialize_isHomogeneous R (schur_isHomogeneous R μ) m

/-- The Schur function of the empty partition is `1`, by the empty-determinant convention. -/
theorem schur_zero (R : Type*) [CommRing R] (μ : Nat.Partition 0) : schur R μ = 1 := by
  have hz : partitionLength μ = 0 := by
    rw [partitionLength_eq_card, Nat.Partition.partition_zero_parts, Multiset.card_zero]
  let : IsEmpty (Fin (partitionLength μ)) := by
    rw [hz]
    infer_instance
  exact Matrix.det_isEmpty

/-- A partition of size `n` with one nonzero part has Schur function `h_n`. -/
theorem schur_of_length_one (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ = 1) : schur R μ = complete R n := by
  let i₀ : Fin (partitionLength μ) := ⟨0, by omega⟩
  let : Unique (Fin (partitionLength μ)) := {
    default := i₀
    uniq i := by
      apply Fin.ext
      have hi := i.isLt
      change (i : ℕ) = 0
      omega }
  have hrow : partitionRow μ (default : Fin (partitionLength μ)) = n := by
    simpa only [Finset.univ_unique, Finset.sum_singleton] using partitionRow_sum μ
  rw [schur, Matrix.det_unique]
  change completeInt R ((partitionRow μ default : ℤ) -
    ((default : Fin (partitionLength μ)) : ℕ) + ((default : Fin (partitionLength μ)) : ℕ)) = complete R n
  rw [sub_add_cancel, hrow, completeInt_natCast]

/-- The single-row Schur function is `h_n`; the statement also includes `n = 0`, where both sides
are `1`. -/
theorem schur_indiscrete (R : Type*) [CommRing R] (n : ℕ) :
    schur R (Nat.Partition.indiscrete n) = complete R n := by
  by_cases hn : n = 0
  · subst n
    rw [schur_zero, complete_zero]
  · apply schur_of_length_one
    rw [partitionLength_eq_card, Nat.Partition.indiscrete_parts hn, Multiset.card_singleton]

end LeanSF.SymmetricFunction
