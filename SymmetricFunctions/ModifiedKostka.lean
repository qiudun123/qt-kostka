module

public import SymmetricFunctions.HomogeneousPolynomialSpecialization
public import SymmetricFunctions.ModifiedMacdonaldBasis
public import SymmetricFunctions.SchurHall
public import SymmetricFunctions.NaturalParameterPolynomial

/-!
# Modified Kostka coefficients

The coordinates belong initially to the rational function field. The Schur
expansion is valid on every finite alphabet, while extraction by a single
alternant requires space for all the rows of the requested partition.
-/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- The Schur coordinate of the normalized modified Macdonald polynomial.
The first partition indexes the Schur basis and the second the Macdonald basis. -/
noncomputable def modifiedKostka {n : ℕ} (lam mu : Nat.Partition n) : RationalFunction :=
  (schurBasis RationalFunction n).repr (modifiedMacdonaldBasis n mu) lam

/-- The coordinate read by the ordinary Hall form, with no parameter twist. -/
theorem modifiedKostka_eq_hall {n : ℕ} (lam mu : Nat.Partition n) :
    modifiedKostka lam mu =
      hallForm RationalFunction (schur RationalFunction lam) (modifiedMacdonald mu) :=
  (hallForm_schur_eq_schurCoeff RationalFunction n lam (modifiedMacdonaldBasis n mu)).symm

/-- The one-row coordinate is one, also in degree zero. -/
theorem modifiedKostka_indiscrete_left {n : ℕ} (mu : Nat.Partition n) :
    modifiedKostka (Nat.Partition.indiscrete n) mu = 1 := by
  rw [modifiedKostka_eq_hall, (hallForm_isSymm RationalFunction).eq]
  exact modifiedMacdonald_hallNormalization mu

/-- Expansion in the homogeneous Schur basis in degree `n`. -/
theorem modifiedMacdonaldBasis_schur_expansion {n : ℕ} (mu : Nat.Partition n) :
    modifiedMacdonaldBasis n mu =
      ∑ lam : Nat.Partition n, modifiedKostka lam mu • schurBasis RationalFunction n lam :=
  ((schurBasis RationalFunction n).sum_repr (modifiedMacdonaldBasis n mu)).symm

/-- Stable Schur expansion after forgetting only the homogeneous-submodule proof. -/
theorem modifiedMacdonald_schur_expansion {n : ℕ} (mu : Nat.Partition n) :
    modifiedMacdonald mu =
      ∑ lam : Nat.Partition n, modifiedKostka lam mu • schur RationalFunction lam := by
  have h := congrArg (homogeneousSubmodule RationalFunction n).subtype
    (modifiedMacdonaldBasis_schur_expansion mu)
  simpa only [map_sum, map_smul, Submodule.subtype_apply, schurBasis_coe,
    modifiedMacdonald] using h

/-- Schur expansion in ordinary letters. This includes alphabets smaller than the degree. -/
theorem specialize_modifiedMacdonald_schur_expansion {n : ℕ} (mu : Nat.Partition n) (N : ℕ) :
    (specialize RationalFunction N (modifiedMacdonald mu)).val =
      ∑ lam : Nat.Partition n, modifiedKostka lam mu • finiteSchur RationalFunction N lam := by
  change homogeneousPolynomialSpecialize RationalFunction N n (modifiedMacdonaldBasis n mu) = _
  rw [modifiedMacdonaldBasis_schur_expansion, map_sum]
  simp only [map_smul, homogeneousPolynomialSpecialize_schurBasis]

/-- A single finite alternant coefficient recovers the stable coordinate whenever
the alphabet has at least as many letters as the Schur index has parts. -/
theorem modifiedKostka_eq_alternant_coeff {n : ℕ} (lam mu : Nat.Partition n)
    (N : ℕ) (hN : partitionLength lam ≤ N) :
    modifiedKostka lam mu =
      ((specialize RationalFunction N (modifiedMacdonald mu)).val *
        staircaseAlternant RationalFunction N).coeff
        (alphabetExponent (partitionAlternantExponent lam N)) := by
  rw [modifiedKostka_eq_hall]
  exact hallForm_schur_eq_alternant_coefficient RationalFunction lam N hN _

/-- Identification of any proposed Schur coefficients by a stable expansion.
Orthogonality separates the coefficients without any finite alphabet choice. -/
theorem modifiedMacdonald_eq_schur_sum_iff {n : ℕ} (mu : Nat.Partition n)
    (a : Nat.Partition n → RationalFunction) :
    modifiedMacdonald mu = ∑ lam, a lam • schur RationalFunction lam ↔
      ∀ lam, modifiedKostka lam mu = a lam := by
  classical
  constructor
  · intro h lam
    rw [modifiedKostka_eq_hall, h, map_sum]
    simp [map_smul, hallForm_schur_schur]
  · intro h
    rw [modifiedMacdonald_schur_expansion]
    simp only [h]

/-- Testing a proposed expansion on one sufficiently large alphabet is faithful.
The converse in this equivalence uses the degree bound. -/
theorem specialize_modifiedMacdonald_eq_schur_sum_iff {n N : ℕ} (hn : n ≤ N)
    (mu : Nat.Partition n) (a : Nat.Partition n → RationalFunction) :
    (specialize RationalFunction N (modifiedMacdonald mu)).val =
        ∑ lam, a lam • finiteSchur RationalFunction N lam ↔
      ∀ lam, modifiedKostka lam mu = a lam := by
  constructor
  · intro h
    have hhom : modifiedMacdonaldBasis n mu =
        ∑ lam, a lam • schurBasis RationalFunction n lam := by
      apply homogeneousPolynomialSpecialize_injective RationalFunction hn
      rw [map_sum]
      simp only [map_smul, homogeneousPolynomialSpecialize_schurBasis]
      rw [homogeneousPolynomialSpecialize_apply]
      exact h
    apply (modifiedMacdonald_eq_schur_sum_iff mu a).mp
    simpa only [map_sum, map_smul, Submodule.subtype_apply, schurBasis_coe,
      modifiedMacdonald] using congrArg (homogeneousSubmodule RationalFunction n).subtype hhom
  · intro h
    rw [specialize_modifiedMacdonald_schur_expansion]
    simp only [h]

end LeanSF.CoefficientField
