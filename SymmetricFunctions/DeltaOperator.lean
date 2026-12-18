module

public import SymmetricFunctions.DiagramAlphabet
public import SymmetricFunctions.MacdonaldConstants
import all Mathlib.RingTheory.OreLocalization.Basic

/-!
# Delta and primed Delta operators

For a partition `μ`, let `B_μ` be the sum of its cell weights
`q^(coarm c)t^(coleg c)`.  The spectral operators have eigenvalues `f[B_μ]`
and `f[B_μ-1]` on `H̃_μ`.  The subtraction in `B_μ-1` is plethystic:
`p_n[B_μ-1] = p_n[B_μ]-1`, not evaluation at ordinary negated letters.

Both are full-space algebra actions preserving degree, and commute with
every operator diagonal in the same Macdonald basis.  On the empty diagram,
`B = 0` while `B-1 = -1` remains a virtual alphabet.  Thus the primed
operator's constant-input eigenvalue is `f[-1]`, not generally `f[0]`.
-/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- The algebra map sending a stable function `f` to its family of plethystic values `f[B_μ]` over
all partition sizes. -/
@[expose] noncomputable def diagramSpectralEvaluation :
    Symmetric →ₐ[RationalFunction] ((Σ n, Nat.Partition n) → RationalFunction) where
  toFun f μ := diagramAlphabet (YoungDiagram.ofPartition μ.2) f
  map_zero' := by ext μ; exact map_zero _
  map_one' := by ext μ; exact map_one _
  map_add' f g := by ext μ; exact map_add _ f g
  map_mul' f g := by ext μ; exact map_mul _ f g
  commutes' r := by ext μ; exact (diagramAlphabet _).commutes r

/-- The algebra map sending `f` to the spectral family `f[B_μ-1]`, using virtual alphabet
subtraction even for the empty partition. -/
@[expose] noncomputable def diagramPrimeSpectralEvaluation :
    Symmetric →ₐ[RationalFunction] ((Σ n, Nat.Partition n) → RationalFunction) where
  toFun f μ := diagramPrimeAlphabet (YoungDiagram.ofPartition μ.2) f
  map_zero' := by ext μ; exact map_zero _
  map_one' := by ext μ; exact map_one _
  map_add' f g := by ext μ; exact map_add _ f g
  map_mul' f g := by ext μ; exact map_mul _ f g
  commutes' r := by ext μ; exact (diagramPrimeAlphabet _).commutes r

/-- The full-space Delta action `f ↦ Delta_f`, diagonal on `H̃_μ` with eigenvalue `f[B_μ]`. -/
@[expose] noncomputable def delta :
    Symmetric →ₐ[RationalFunction] Module.End RationalFunction Symmetric :=
  modifiedMacdonaldSpectral.comp diagramSpectralEvaluation

/-- The full-space primed Delta action `f ↦ Delta'_f`, diagonal on `H̃_μ` with eigenvalue
`f[B_μ-1]`. The prime changes the alphabet, not the polynomial parameter by ordinary variable
subtraction. -/
@[expose] noncomputable def deltaPrime :
    Symmetric →ₐ[RationalFunction] Module.End RationalFunction Symmetric :=
  modifiedMacdonaldSpectral.comp diagramPrimeSpectralEvaluation

/-- The defining spectral formula `Delta_f H̃_μ = f[B_μ] H̃_μ` for any partition. -/
@[simp] theorem delta_modifiedMacdonald (f : Symmetric) {n : ℕ} (μ : Nat.Partition n) :
    delta f (modifiedMacdonald μ) =
      diagramAlphabet (YoungDiagram.ofPartition μ) f • modifiedMacdonald μ :=
  modifiedMacdonaldSpectral_modifiedMacdonald _ μ

/-- The defining spectral formula `Delta'_f H̃_μ = f[B_μ-1] H̃_μ`, including the virtual
empty-diagram case. -/
@[simp] theorem deltaPrime_modifiedMacdonald (f : Symmetric) {n : ℕ} (μ : Nat.Partition n) :
    deltaPrime f (modifiedMacdonald μ) =
      diagramPrimeAlphabet (YoungDiagram.ofPartition μ) f • modifiedMacdonald μ :=
  modifiedMacdonaldSpectral_modifiedMacdonald _ μ

/-- A Delta operator preserves the homogeneous degree of its input, independently of the degree of
its parameter. -/
theorem delta_isHomogeneous (f : Symmetric) {n : ℕ} {g : Symmetric} (hg : IsHomogeneous g n) :
    IsHomogeneous (delta f g) n := modifiedMacdonaldSpectral_isHomogeneous _ hg

/-- A primed Delta operator preserves the homogeneous degree of its input, independently of the
degree of its parameter. -/
theorem deltaPrime_isHomogeneous (f : Symmetric) {n : ℕ} {g : Symmetric} (hg : IsHomogeneous g n) :
    IsHomogeneous (deltaPrime f g) n := modifiedMacdonaldSpectral_isHomogeneous _ hg

/-- Every Delta operator commutes with an arbitrary operator diagonal in the actual modified
Macdonald basis. -/
theorem delta_spectral_commute (f : Symmetric) (a : (Σ n, Nat.Partition n) → RationalFunction) :
    Commute (delta f) (modifiedMacdonaldSpectral a) := modifiedMacdonaldSpectral_commute _ _

/-- Every primed Delta operator commutes with an arbitrary operator diagonal in the actual modified
Macdonald basis. -/
theorem deltaPrime_spectral_commute (f : Symmetric) (a : (Σ n, Nat.Partition n) → RationalFunction) :
    Commute (deltaPrime f) (modifiedMacdonaldSpectral a) := modifiedMacdonaldSpectral_commute _ _

/-- Two Delta operators commute, since their eigenvalues multiply pointwise on the modified
Macdonald basis. -/
theorem delta_commute (f g : Symmetric) : Commute (delta f) (delta g) := delta_spectral_commute f _

/-- Two primed Delta operators commute on the full stable algebra. -/
theorem deltaPrime_commute (f g : Symmetric) : Commute (deltaPrime f) (deltaPrime g) :=
  deltaPrime_spectral_commute f _

/-- An unprimed Delta operator commutes with a primed Delta operator. -/
theorem delta_deltaPrime_commute (f g : Symmetric) : Commute (delta f) (deltaPrime g) :=
  delta_spectral_commute f _

/-- Every Delta operator commutes with nabla on all stable functions. -/
theorem delta_nabla_commute (f : Symmetric) : Commute (delta f) nabla.toLinearMap := by
  rw [nabla_eq_spectral]
  exact delta_spectral_commute f _

/-- Every Delta operator commutes with Pi on all stable functions. -/
theorem delta_macdonaldPi_commute (f : Symmetric) : Commute (delta f) macdonaldPi.toLinearMap := by
  rw [macdonaldPi_eq_spectral]
  exact delta_spectral_commute f _

/-- Every primed Delta operator commutes with nabla on all stable functions. -/
theorem deltaPrime_nabla_commute (f : Symmetric) : Commute (deltaPrime f) nabla.toLinearMap := by
  rw [nabla_eq_spectral]
  exact deltaPrime_spectral_commute f _

/-- Every primed Delta operator commutes with Pi on all stable functions. -/
theorem deltaPrime_macdonaldPi_commute (f : Symmetric) : Commute (deltaPrime f) macdonaldPi.toLinearMap := by
  rw [macdonaldPi_eq_spectral]
  exact deltaPrime_spectral_commute f _

/-- A Delta operator is self-adjoint for the Macdonald star form. -/
theorem delta_star_adjoint (f g h : Symmetric) : starForm (delta f g) h = starForm g (delta f h) :=
  modifiedMacdonaldSpectral_star_adjoint _ g h

/-- A primed Delta operator is self-adjoint for the Macdonald star form. -/
theorem deltaPrime_star_adjoint (f g h : Symmetric) :
    starForm (deltaPrime f g) h = starForm g (deltaPrime f h) :=
  modifiedMacdonaldSpectral_star_adjoint _ g h

/-- The unprimed Delta action on `1` is the scalar `f[0]`, embedded in the stable algebra. -/
@[simp] theorem delta_one_input (f : Symmetric) :
    delta f (1 : Symmetric) = MvPolynomial.C (zeroAlphabet RationalFunction f) := by
  with_unfolding_all
    have h := delta_modifiedMacdonald f (Nat.Partition.indiscrete 0)
    rw [modifiedMacdonald_zero] at h
    have hz : diagramB (YoungDiagram.ofPartition (Nat.Partition.indiscrete 0)) = 0 := by
      rw [diagramB_eq_sum, partitionDiagram_zero_cells, Finset.sum_empty]
    simpa only [diagramAlphabet, hz, scalarAlphabet_zero, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, mul_one] using h

/-- The primed Delta action on `1` is the scalar plethystic evaluation `f[-1]`. For every positive
power sum, the virtual alphabet `-1` evaluates to `-1`. -/
@[simp] theorem deltaPrime_one_input (f : Symmetric) :
    deltaPrime f (1 : Symmetric) = MvPolynomial.C (scalarAlphabet (-1) f) := by
  with_unfolding_all
    have h := deltaPrime_modifiedMacdonald f (Nat.Partition.indiscrete 0)
    rw [modifiedMacdonald_zero] at h
    have hz : diagramB (YoungDiagram.ofPartition (Nat.Partition.indiscrete 0)) = 0 := by
      rw [diagramB_eq_sum, partitionDiagram_zero_cells, Finset.sum_empty]
    simpa only [diagramPrimeAlphabet, hz, zero_sub, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, mul_one] using h

/-- For the first power sum, removing the unit letter from `B_μ` subtracts the identity operator:
`Delta'_(p_1) = Delta_(p_1) - Id`. -/
theorem deltaPrime_powerSum_one :
    deltaPrime (powerSum RationalFunction 1) = delta (powerSum RationalFunction 1) - 1 := by
  with_unfolding_all
    apply modifiedMacdonaldGlobalBasis.ext
    rintro ⟨n, μ⟩
    rw [modifiedMacdonaldGlobalBasis_apply, LinearMap.sub_apply, Module.End.one_apply,
      deltaPrime_modifiedMacdonald, delta_modifiedMacdonald, diagramPrimeAlphabet_powerSum,
      diagramAlphabet_powerSum, sub_smul, one_smul]

/-- Identify the actual degree-preserving mode `D0` as `Id - M Delta_(p_1)`, with `M = (1-q)(1-t)`. -/
theorem D0_eq_one_sub_delta_powerSum_one :
    D0 = 1 - M • delta (powerSum RationalFunction 1) := by
  with_unfolding_all
    apply modifiedMacdonaldGlobalBasis.ext
    rintro ⟨n, μ⟩
    rw [modifiedMacdonaldGlobalBasis_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, modifiedMacdonald_eigenvalue, delta_modifiedMacdonald]
    simp only [diagramAlphabet, scalarAlphabet_powerSum, adams_one, AlgHom.id_apply,
      partitionCandidateEigenvalue, diagramCandidateEigenvalue,
      sub_smul, one_smul, mul_smul]

end LeanSF.CoefficientField
