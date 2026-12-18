module

public import SymmetricFunctions.CompleteBasisCoefficients
public import SymmetricFunctions.OmegaBaseChange
public import SymmetricFunctions.CoefficientSemilinearMap

/-! The actual complete product basis and its coordinates commute with coefficient maps. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem coefficientBaseChange_completeProduct (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] {n : ℕ} (μ : Nat.Partition n) :
    coefficientBaseChange R S (completeProduct R μ) = completeProduct S μ := by
  rw [completeProduct, map_multiset_prod, Multiset.map_map, completeProduct]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro j _
  exact coefficientBaseChange_complete R S j

theorem completeBasis_repr_coefficientMap (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) (f : homogeneousSubmodule R n) (μ : Nat.Partition n) :
    algebraMap R S ((completeBasis R n).repr f μ) =
      (completeBasis S n).repr (homogeneousCoefficientMap (algebraMap R S) n f) μ := by
  rw [completeBasis_repr_eq_coeff, completeBasis_repr_eq_coeff, homogeneousCoefficientMap_coe]
  have h := congrArg (fun p : SymmetricFunction S => p.coeff (partitionExponent μ))
    (coefficientBaseChange_omega R S f.val)
  exact h

end LeanSF.SymmetricFunction
