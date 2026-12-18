module

public import SymmetricFunctions.ModifiedMacdonaldSpectralAdjoint
public import SymmetricFunctions.DiagramSpectralData
import all Mathlib.RingTheory.OreLocalization.Basic

/-!
# Pi and nabla on the modified Macdonald basis

Both operators are linear equivalences of the full stable algebra over
`RationalFunction = ℚ(q,t)`.  On `H̃_μ`, nabla has eigenvalue
`T_μ = ∏_(c in μ) q^(coarm c) t^(coleg c)` and Pi has eigenvalue
`Π_μ = ∏_(c in μ, c ≠ (0,0)) (1-q^(coarm c)t^(coleg c))`.
The proved nonvanishing of these products supplies the inverse operators.

Empty products equal `1`, so both operators fix constants.  They preserve
homogeneous degree, commute, and are self-adjoint for the Macdonald star form.
These are stable operators; transport to a finite alphabet requires its own
degree-sensitive specialization interface.
-/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- The stable Macdonald operator `∇`, a linear equivalence with eigenvalue `T_μ` on the actual
modified Macdonald polynomial `H̃_μ`. The empty-diagram eigenvalue is `1`. -/
@[expose] noncomputable def nabla : Symmetric ≃ₗ[RationalFunction] Symmetric :=
  modifiedMacdonaldSpectralEquiv (fun μ => diagramTUnit (YoungDiagram.ofPartition μ.2))

/-- The stable operator `Π`, diagonal on `H̃_μ` with eigenvalue the product of `1-q^a t^l` over
cells other than the origin. It fixes constants and is invertible over `ℚ(q,t)`. -/
@[expose] noncomputable def macdonaldPi : Symmetric ≃ₗ[RationalFunction] Symmetric :=
  modifiedMacdonaldSpectralEquiv (fun μ => diagramPiUnit (YoungDiagram.ofPartition μ.2))

/-- Identify nabla's linear map with the common modified-Macdonald spectral construction using the
weights `partitionT`. -/
theorem nabla_eq_spectral :
    nabla.toLinearMap = modifiedMacdonaldSpectral (fun μ => partitionT μ.2) := by
  with_unfolding_all
    rfl

/-- Identify Pi's linear map with the common modified-Macdonald spectral construction using the
weights `partitionPi`. -/
theorem macdonaldPi_eq_spectral :
    macdonaldPi.toLinearMap = modifiedMacdonaldSpectral (fun μ => partitionPi μ.2) := by
  with_unfolding_all
    rfl

/-- The spectral action `∇ H̃_μ = T_μ H̃_μ` for every partition, including the empty partition. -/
@[simp] theorem nabla_modifiedMacdonald {n : ℕ} (μ : Nat.Partition n) :
    nabla (modifiedMacdonald μ) = partitionT μ • modifiedMacdonald μ := by
  change nabla.toLinearMap (modifiedMacdonald μ) = _
  rw [nabla_eq_spectral, modifiedMacdonaldSpectral_modifiedMacdonald]

/-- The spectral action `Π H̃_μ = Π_μ H̃_μ` with the origin omitted from the Pi product. -/
@[simp] theorem macdonaldPi_modifiedMacdonald {n : ℕ} (μ : Nat.Partition n) :
    macdonaldPi (modifiedMacdonald μ) = partitionPi μ • modifiedMacdonald μ := by
  change macdonaldPi.toLinearMap (modifiedMacdonald μ) = _
  rw [macdonaldPi_eq_spectral, modifiedMacdonaldSpectral_modifiedMacdonald]

/-- The inverse nabla operator acts on `H̃_μ` by the reciprocal eigenvalue `T_μ⁻¹`. -/
@[simp] theorem nabla_symm_modifiedMacdonald {n : ℕ} (μ : Nat.Partition n) :
    nabla.symm (modifiedMacdonald μ) = (partitionT μ)⁻¹ • modifiedMacdonald μ := by
  with_unfolding_all
    simp only [nabla, modifiedMacdonaldSpectralEquiv_symm_apply,
      modifiedMacdonaldSpectral_modifiedMacdonald, diagramTUnit,
      Units.val_inv_eq_inv_val, Units.val_mk0, partitionT]

/-- The inverse Pi operator acts on `H̃_μ` by the reciprocal eigenvalue `Π_μ⁻¹`. -/
@[simp] theorem macdonaldPi_symm_modifiedMacdonald {n : ℕ} (μ : Nat.Partition n) :
    macdonaldPi.symm (modifiedMacdonald μ) = (partitionPi μ)⁻¹ • modifiedMacdonald μ := by
  with_unfolding_all
    simp only [macdonaldPi, modifiedMacdonaldSpectralEquiv_symm_apply,
      modifiedMacdonaldSpectral_modifiedMacdonald, diagramPiUnit,
      Units.val_inv_eq_inv_val, Units.val_mk0, partitionPi]

/-- Nabla preserves the symmetric-function degree of a homogeneous input. -/
theorem nabla_isHomogeneous {n : ℕ} {f : Symmetric} (hf : IsHomogeneous f n) :
    IsHomogeneous (nabla f) n := by
  change IsHomogeneous (nabla.toLinearMap f) n
  rw [nabla_eq_spectral]
  exact modifiedMacdonaldSpectral_isHomogeneous _ hf

/-- Pi preserves the symmetric-function degree of a homogeneous input. -/
theorem macdonaldPi_isHomogeneous {n : ℕ} {f : Symmetric} (hf : IsHomogeneous f n) :
    IsHomogeneous (macdonaldPi f) n := by
  change IsHomogeneous (macdonaldPi.toLinearMap f) n
  rw [macdonaldPi_eq_spectral]
  exact modifiedMacdonaldSpectral_isHomogeneous _ hf

/-- Inverse nabla preserves homogeneous degree. -/
theorem nabla_symm_isHomogeneous {n : ℕ} {f : Symmetric} (hf : IsHomogeneous f n) :
    IsHomogeneous (nabla.symm f) n := by
  rw [nabla, modifiedMacdonaldSpectralEquiv_symm_apply]
  exact modifiedMacdonaldSpectral_isHomogeneous _ hf

/-- Inverse Pi preserves homogeneous degree. -/
theorem macdonaldPi_symm_isHomogeneous {n : ℕ} {f : Symmetric} (hf : IsHomogeneous f n) :
    IsHomogeneous (macdonaldPi.symm f) n := by
  rw [macdonaldPi, modifiedMacdonaldSpectralEquiv_symm_apply]
  exact modifiedMacdonaldSpectral_isHomogeneous _ hf

/-- Nabla and Pi commute as linear operators because they are diagonal in the same modified
Macdonald basis. -/
theorem nabla_macdonaldPi_commute : Commute nabla.toLinearMap macdonaldPi.toLinearMap := by
  rw [nabla_eq_spectral, macdonaldPi_eq_spectral]
  exact modifiedMacdonaldSpectral_commute _ _

/-- Nabla is self-adjoint for the Macdonald star scalar product, with no homogeneity restriction on
the two arguments. -/
theorem nabla_star_adjoint (f g : Symmetric) : starForm (nabla f) g = starForm f (nabla g) := by
  change starForm (nabla.toLinearMap f) g = starForm f (nabla.toLinearMap g)
  rw [nabla_eq_spectral]
  exact modifiedMacdonaldSpectral_star_adjoint _ f g

/-- Pi is self-adjoint for the Macdonald star scalar product, with no homogeneity restriction on the
two arguments. -/
theorem macdonaldPi_star_adjoint (f g : Symmetric) :
    starForm (macdonaldPi f) g = starForm f (macdonaldPi g) := by
  change starForm (macdonaldPi.toLinearMap f) g = starForm f (macdonaldPi.toLinearMap g)
  rw [macdonaldPi_eq_spectral]
  exact modifiedMacdonaldSpectral_star_adjoint _ f g

end LeanSF.CoefficientField
