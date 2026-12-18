module

public import SymmetricFunctions.HomogeneousSpecialization
public import SymmetricFunctions.SchurSemantics
public import SymmetricFunctions.PartitionMonomial
public import SymmetricFunctions.BiorthogonalBasis

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## FiniteGradedBases -/

section

/-! Classical finite-alphabet bases in the faithful range N >= degree. -/

@[expose] public section

open Module

namespace LeanSF.SymmetricFunction

noncomputable def finiteElementaryBasis (R : Type*) [CommRing R] (m n : ℕ) (hnm : n ≤ m) :
    Basis (Nat.Partition n) R (finiteHomogeneousSubmodule R m n) :=
  (elementaryBasis R n).map (homogeneousSpecializationEquiv R m n hnm)

noncomputable def finiteCompleteBasis (R : Type*) [CommRing R] (m n : ℕ) (hnm : n ≤ m) :
    Basis (Nat.Partition n) R (finiteHomogeneousSubmodule R m n) :=
  (completeBasis R n).map (homogeneousSpecializationEquiv R m n hnm)

noncomputable def finitePowerBasis (R : Type*) [CommRing R] [Algebra ℚ R]
    (m n : ℕ) (hnm : n ≤ m) : Basis (Nat.Partition n) R (finiteHomogeneousSubmodule R m n) :=
  (powerBasis R n).map (homogeneousSpecializationEquiv R m n hnm)

noncomputable def finiteSchurBasis (R : Type*) [CommRing R] (m n : ℕ) (hnm : n ≤ m) :
    Basis (Nat.Partition n) R (finiteHomogeneousSubmodule R m n) :=
  (schurBasis R n).map (homogeneousSpecializationEquiv R m n hnm)

theorem finiteElementaryBasis_coe (R : Type*) [CommRing R] (m n : ℕ) (hnm : n ≤ m)
    (μ : Nat.Partition n) :
    (finiteElementaryBasis R m n hnm μ).val.val = MvPolynomial.esymmPart (Fin m) R μ := by
  simp only [finiteElementaryBasis, Basis.map_apply]
  change (specialize R m (elementaryBasis R n μ).val).val = _
  rw [elementaryBasis_eq_product, specialize_elementaryProduct]

theorem finiteCompleteBasis_coe (R : Type*) [CommRing R] (m n : ℕ) (hnm : n ≤ m)
    (μ : Nat.Partition n) :
    (finiteCompleteBasis R m n hnm μ).val.val = MvPolynomial.hsymmPart (Fin m) R μ := by
  simp only [finiteCompleteBasis, Basis.map_apply]
  change (specialize R m (completeBasis R n μ).val).val = _
  rw [completeBasis_eq_product, specialize_completeProduct]

theorem finitePowerBasis_coe (R : Type*) [CommRing R] [Algebra ℚ R]
    (m n : ℕ) (hnm : n ≤ m) (μ : Nat.Partition n) :
    (finitePowerBasis R m n hnm μ).val.val = MvPolynomial.psumPart (Fin m) R μ := by
  simp only [finitePowerBasis, Basis.map_apply]
  change (specialize R m (powerBasis R n μ).val).val = _
  rw [powerBasis_eq_product, specialize_powerProduct]

theorem finiteSchurBasis_coe (R : Type*) [CommRing R] (m n : ℕ) (hnm : n ≤ m)
    (μ : Nat.Partition n) : (finiteSchurBasis R m n hnm μ).val.val = finiteSchur R m μ := by
  simp only [finiteSchurBasis, Basis.map_apply]
  change (specialize R m (schurBasis R n μ).val).val = _
  rw [schurBasis_coe, specialize_schur]

end LeanSF.SymmetricFunction

end

/-! ## FiniteMonomialBasis -/

section

/-! The actual finite monomial-symmetric basis over every commutative ring in the faithful range. -/

@[expose] public section

open Module

namespace LeanSF.SymmetricFunction

noncomputable def finiteMonomialElement (R : Type*) [CommSemiring R] (m : ℕ)
    {n : ℕ} (μ : Nat.Partition n) : finiteHomogeneousSubmodule R m n :=
  ⟨⟨MvPolynomial.msymm (Fin m) R μ, MvPolynomial.msymm_isSymmetric (Fin m) R μ⟩,
    msymm_isHomogeneous μ⟩

noncomputable def finiteMonomialCoefficient (R : Type*) [CommSemiring R] (m n : ℕ)
    (hnm : n ≤ m) (μ : Nat.Partition n) : finiteHomogeneousSubmodule R m n →ₗ[R] R :=
  (MvPolynomial.lcoeff R (partitionAlphabetSym m μ hnm).val.toFinsupp).comp
    ((MvPolynomial.symmetricSubalgebra (Fin m) R).val.toLinearMap.comp
      (finiteHomogeneousSubmodule R m n).subtype)

theorem finiteMonomialCoefficient_element (R : Type*) [CommSemiring R] (m n : ℕ)
    (hnm : n ≤ m) (μ ν : Nat.Partition n) :
    finiteMonomialCoefficient R m n hnm μ (finiteMonomialElement R m ν) =
      if μ = ν then 1 else 0 := by
  change (MvPolynomial.msymm (Fin m) R ν).coeff (partitionAlphabetSym m μ hnm).val.toFinsupp = _
  rw [coeff_msymm_of_sym, partitionAlphabetSym_shape]

noncomputable def finiteMonomialBasis (R : Type*) [CommRing R] (m n : ℕ) (hnm : n ≤ m) :
    Basis (Nat.Partition n) R (finiteHomogeneousSubmodule R m n) := by
  classical
  letI : Fintype (Nat.Partition n) := Fintype.ofFinite _
  exact basisOfBiorthogonal (finiteElementaryBasis R m n hnm) (finiteMonomialElement R m)
    (finiteMonomialCoefficient R m n hnm) (finiteMonomialCoefficient_element R m n hnm)

theorem finiteMonomialBasis_apply (R : Type*) [CommRing R] (m n : ℕ) (hnm : n ≤ m)
    (μ : Nat.Partition n) : finiteMonomialBasis R m n hnm μ = finiteMonomialElement R m μ := by
  classical
  unfold finiteMonomialBasis
  exact basisOfBiorthogonal_apply (finiteElementaryBasis R m n hnm) (finiteMonomialElement R m)
    (finiteMonomialCoefficient R m n hnm) (finiteMonomialCoefficient_element R m n hnm) μ

theorem finiteMonomialBasis_coe (R : Type*) [CommRing R] (m n : ℕ) (hnm : n ≤ m)
    (μ : Nat.Partition n) :
    (finiteMonomialBasis R m n hnm μ).val.val = MvPolynomial.msymm (Fin m) R μ := by
  rw [finiteMonomialBasis_apply]
  rfl

theorem finiteMonomialBasis_repr (R : Type*) [CommRing R] (m n : ℕ) (hnm : n ≤ m)
    (f : finiteHomogeneousSubmodule R m n) (μ : Nat.Partition n) :
    (finiteMonomialBasis R m n hnm).repr f μ =
      f.val.val.coeff (partitionAlphabetSym m μ hnm).val.toFinsupp := by
  classical
  unfold finiteMonomialBasis
  exact basisOfBiorthogonal_repr (finiteElementaryBasis R m n hnm) (finiteMonomialElement R m)
    (finiteMonomialCoefficient R m n hnm) (finiteMonomialCoefficient_element R m n hnm) f μ

end LeanSF.SymmetricFunction

end

