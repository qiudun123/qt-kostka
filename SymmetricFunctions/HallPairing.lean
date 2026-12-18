module

public import SymmetricFunctions.DiagonalPairing
public import SymmetricFunctions.PartitionNorms

/-!
# Hall, Macdonald and star pairings on every homogeneous component

The diagonal basis is the actual proved power-product basis. Symmetry and
nondegeneracy follow from explicit nonzero norms; no Macdonald basis is assumed.
-/

@[expose] public section

namespace LeanSF.CoefficientField

noncomputable def hallPairing (n : ℕ) :
    LinearMap.BilinForm RationalFunction (SymmetricFunction.homogeneousSubmodule RationalFunction n) :=
  diagonalPairing (SymmetricFunction.powerBasis RationalFunction n) hallNorm

noncomputable def macdonaldPairing (n : ℕ) :
    LinearMap.BilinForm RationalFunction (SymmetricFunction.homogeneousSubmodule RationalFunction n) :=
  diagonalPairing (SymmetricFunction.powerBasis RationalFunction n) macdonaldNorm

noncomputable def starPairing (n : ℕ) :
    LinearMap.BilinForm RationalFunction (SymmetricFunction.homogeneousSubmodule RationalFunction n) :=
  diagonalPairing (SymmetricFunction.powerBasis RationalFunction n) starNorm

@[simp] theorem hallPairing_powerBasis (n : ℕ) (μ ν : Nat.Partition n) :
    hallPairing n (SymmetricFunction.powerBasis RationalFunction n μ)
      (SymmetricFunction.powerBasis RationalFunction n ν) = if μ = ν then hallNorm μ else 0 :=
  diagonalPairing_basis _ _ μ ν

@[simp] theorem macdonaldPairing_powerBasis (n : ℕ) (μ ν : Nat.Partition n) :
    macdonaldPairing n (SymmetricFunction.powerBasis RationalFunction n μ)
      (SymmetricFunction.powerBasis RationalFunction n ν) = if μ = ν then macdonaldNorm μ else 0 :=
  diagonalPairing_basis _ _ μ ν

@[simp] theorem starPairing_powerBasis (n : ℕ) (μ ν : Nat.Partition n) :
    starPairing n (SymmetricFunction.powerBasis RationalFunction n μ)
      (SymmetricFunction.powerBasis RationalFunction n ν) = if μ = ν then starNorm μ else 0 :=
  diagonalPairing_basis _ _ μ ν

theorem hallPairing_isSymm (n : ℕ) : (hallPairing n).IsSymm := diagonalPairing_isSymm _ _
theorem macdonaldPairing_isSymm (n : ℕ) : (macdonaldPairing n).IsSymm := diagonalPairing_isSymm _ _
theorem starPairing_isSymm (n : ℕ) : (starPairing n).IsSymm := diagonalPairing_isSymm _ _

theorem hallPairing_nondegenerate (n : ℕ) : (hallPairing n).Nondegenerate := by
  unfold hallPairing
  exact diagonalPairing_nondegenerate (SymmetricFunction.powerBasis RationalFunction n) hallNorm
    (fun μ => hallNorm_ne_zero μ)

theorem macdonaldPairing_nondegenerate (n : ℕ) : (macdonaldPairing n).Nondegenerate := by
  unfold macdonaldPairing
  exact diagonalPairing_nondegenerate (SymmetricFunction.powerBasis RationalFunction n) macdonaldNorm
    (fun μ => macdonaldNorm_ne_zero μ)

theorem starPairing_nondegenerate (n : ℕ) : (starPairing n).Nondegenerate := by
  unfold starPairing
  exact diagonalPairing_nondegenerate (SymmetricFunction.powerBasis RationalFunction n) starNorm
    (fun μ => starNorm_ne_zero μ)

end LeanSF.CoefficientField
