module

public import SymmetricFunctions.MacdonaldNormalizationExistence
public import Mathlib.LinearAlgebra.Basis.SMul
import all Mathlib.RingTheory.OreLocalization.Basic

/-!
# The normalized modified Macdonald basis

The degree-`n` basis consists of the actual modified Macdonald polynomials
`H̃_μ` over `ℚ(q,t)`.  It is obtained by rescaling the monic `D0` eigenbasis
to have one-letter evaluation `H̃_μ[1] = 1`.  Equivalently, its Hall pairing
with the single-row Schur function `s_(n) = h_n` is `1`.

`modifiedMacdonaldConditions` combines this normalization with the two
parameter-scaled Schur dominance conditions, indexed by `μ` and its conjugate.
The normalization is proved nonzero before rescaling.  `modifiedMacdonald`
forgets only the homogeneous-submodule proof; it is the same basis vector,
not a separate polynomial definition.  Uniqueness is stated in that degree.
-/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- The normalized modified Macdonald basis in degree `n`, formed from the monic `D0` eigenbasis by
dividing each vector by its nonzero one-letter evaluation. -/
@[expose] noncomputable def modifiedMacdonaldBasis (n : ℕ) : D0SpectralBasis n := by
  with_unfolding_all
    exact (D0MonicEigenbasis n).isUnitSMul
      (w := fun μ => (macdonaldNormalization n (D0MonicEigenbasis n μ))⁻¹)
      (fun μ => isUnit_iff_ne_zero.mpr (inv_ne_zero (macdonaldNormalization_monic_ne_zero n μ)))

/-- Express `H̃_μ` as the monic `D0` eigenvector scaled by the reciprocal of its normalization
functional. -/
theorem modifiedMacdonaldBasis_apply (n : ℕ) (μ : Nat.Partition n) :
    modifiedMacdonaldBasis n μ =
      (macdonaldNormalization n (D0MonicEigenbasis n μ))⁻¹ • D0MonicEigenbasis n μ := by
  with_unfolding_all
    exact Module.Basis.isUnitSMul_apply _ μ

/-- The same normalization identity after forgetting the degree-`n` homogeneous-submodule proof. -/
theorem modifiedMacdonaldBasis_coe (n : ℕ) (μ : Nat.Partition n) :
    (modifiedMacdonaldBasis n μ).val =
      (macdonaldNormalization n (D0MonicEigenbasis n μ))⁻¹ • (D0MonicEigenbasis n μ).val := by
  with_unfolding_all
    rw [modifiedMacdonaldBasis_apply]
    rfl

/-- The stable modified Macdonald polynomial `H̃_μ`, obtained from `modifiedMacdonaldBasis` by
forgetting its homogeneity proof. -/
@[expose] noncomputable def modifiedMacdonald {n : ℕ} (μ : Nat.Partition n) : Symmetric :=
  (modifiedMacdonaldBasis n μ).val

/-- The modified Macdonald polynomial indexed by a partition of `n` is homogeneous of
symmetric-function degree `n`. -/
theorem modifiedMacdonald_isHomogeneous {n : ℕ} (μ : Nat.Partition n) :
    IsHomogeneous (modifiedMacdonald μ) n := (modifiedMacdonaldBasis n μ).property

/-- Every modified Macdonald polynomial is nonzero, since it is a vector in a basis. -/
theorem modifiedMacdonald_ne_zero {n : ℕ} (μ : Nat.Partition n) : modifiedMacdonald μ ≠ 0 := by
  with_unfolding_all
    intro h
    apply (modifiedMacdonaldBasis n).ne_zero μ
    exact Subtype.ext h

/-- The actual `D0` operator acts diagonally on `H̃_μ` with eigenvalue `partitionCandidateEigenvalue
μ`. -/
theorem modifiedMacdonald_eigenvalue {n : ℕ} (μ : Nat.Partition n) :
    D0 (modifiedMacdonald μ) = partitionCandidateEigenvalue μ • modifiedMacdonald μ := by
  with_unfolding_all
    simp only [modifiedMacdonald, modifiedMacdonaldBasis_coe]
    rw [map_smul, D0MonicEigenbasis_eigenvalue, smul_smul, smul_smul, mul_comm]

/-- The normalized basis vector satisfies both parameter-scaled Schur support conditions and has
normalization functional equal to `1`. -/
theorem modifiedMacdonaldBasis_conditions (n : ℕ) (μ : Nat.Partition n) :
    modifiedMacdonaldConditions n μ (modifiedMacdonaldBasis n μ) := by
  with_unfolding_all
    constructor
    · exact (D0SchurConditions_iff_eigenvalue n μ _).mpr (modifiedMacdonald_eigenvalue μ)
    · rw [modifiedMacdonaldBasis_apply, map_smul, smul_eq_mul,
        inv_mul_cancel₀ (macdonaldNormalization_monic_ne_zero n μ)]

/-- The modified Macdonald basis vector satisfies the two scaled-Schur dominance conditions attached
to `μ` and its conjugate. -/
theorem modifiedMacdonald_schurConditions (n : ℕ) (μ : Nat.Partition n) :
    D0SchurConditions n μ (modifiedMacdonaldBasis n μ) :=
  (modifiedMacdonaldBasis_conditions n μ).1

/-- The normalization `H̃_μ[1] = 1`, including the empty partition. -/
@[simp] theorem oneAlphabet_modifiedMacdonald {n : ℕ} (μ : Nat.Partition n) :
    oneAlphabet RationalFunction (modifiedMacdonald μ) = 1 :=
  (modifiedMacdonaldBasis_conditions n μ).2

/-- The equivalent Hall normalization `⟨H̃_μ,s_(n)⟩ = 1`, with the ordinary Hall form and `s_(n) =
h_n`. -/
theorem modifiedMacdonald_hallNormalization {n : ℕ} (μ : Nat.Partition n) :
    hallForm RationalFunction (modifiedMacdonald μ)
      (schur RationalFunction (Nat.Partition.indiscrete n)) = 1 :=
  ((modifiedMacdonaldConditions_iff_hall n μ _).mp (modifiedMacdonaldBasis_conditions n μ)).2

/-- A degree-`n` function satisfying the modified Macdonald support conditions and normalization `1`
equals the actual polynomial `H̃_μ`. -/
theorem modifiedMacdonald_unique (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) (hf : modifiedMacdonaldConditions n μ f) :
    f.val = modifiedMacdonald μ :=
  congrArg Subtype.val (modifiedMacdonaldConditions_unique n μ f (modifiedMacdonaldBasis n μ)
    hf (modifiedMacdonaldBasis_conditions n μ))

end LeanSF.CoefficientField
