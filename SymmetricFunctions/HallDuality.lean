module

public import SymmetricFunctions.FiniteAlphabetAddition
public import SymmetricFunctions.MonomialNaturality

/-! Full h/m Hall duality, proved by actual finite-alphabet coefficient extraction. -/

@[expose] public section

open Module

namespace LeanSF.SymmetricFunction

theorem hallForm_complete_finprod (R : Type*) [CommRing R] [Algebra ℚ R]
    (N : ℕ) (s : Fin N →₀ ℕ) (f : SymmetricFunction R) :
    hallForm R (∏ i, complete R (s i)) f = (specialize R N f).val.coeff s := by
  induction N generalizing f with
  | zero =>
    have hs : s = 0 := Subsingleton.elim _ _
    subst s
    simpa using ((hallForm_isSymm R).eq 1 f).trans (hallForm_right_one_eq_specialize_zero R f)
  | succ N ih =>
    let t : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => s i.succ)
    have ht : t.cons (s 0) = s := by
      apply Finsupp.ext
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    rw [Fin.prod_univ_succ, perp_adjoint]
    change hallForm R (∏ i : Fin N, complete R (t i)) (perp R (complete R (s 0)) f) = _
    rw [ih t, perp_complete_eq_addOneCoefficient, specialize_addOne_coeff, ht]

theorem hallForm_completeProduct_monomialSymmetric (R : Type*) [CommRing R] [Algebra ℚ R]
    {n : ℕ} (ν μ : Nat.Partition n) :
    hallForm R (completeProduct R ν) (monomialSymmetric R μ) = if ν = μ then 1 else 0 := by
  classical
  rw [completeProduct_eq_prod_rows]
  change hallForm R (∏ i, complete R (partitionRowExponent ν i)) (monomialSymmetric R μ) = _
  rw [hallForm_complete_finprod, specialize_monomialSymmetric]
  have hs : (partitionRowSym ν).val.toFinsupp = partitionRowExponent ν :=
    Finsupp.toMultiset_toFinsupp _
  rw [← hs, coeff_msymm_of_sym, partitionRowSym_shape]

end LeanSF.SymmetricFunction

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem hallPairing_completeBasis_monomialBasis (n : ℕ) (ν μ : Nat.Partition n) :
    hallPairing n (completeBasis RationalFunction n ν) (monomialBasis RationalFunction n μ) =
      if ν = μ then 1 else 0 := by
  rw [← hallForm_homogeneous, completeBasis_eq_product, monomialBasis_coe,
    hallForm_completeProduct_monomialSymmetric]

theorem hallPairing_monomialBasis_completeBasis (n : ℕ) (ν μ : Nat.Partition n) :
    hallPairing n (monomialBasis RationalFunction n ν) (completeBasis RationalFunction n μ) =
      if ν = μ then 1 else 0 := by
  rw [(hallPairing_isSymm n).eq, hallPairing_completeBasis_monomialBasis]
  simp only [eq_comm]

theorem hallPairing_completeBasis_eq_monomialCoeff (n : ℕ) (ν : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) :
    hallPairing n (completeBasis RationalFunction n ν) f =
      (monomialBasis RationalFunction n).repr f ν := by
  classical
  have heq : hallPairing n (completeBasis RationalFunction n ν) =
      (monomialBasis RationalFunction n).coord ν := by
    apply (monomialBasis RationalFunction n).ext
    intro μ
    rw [hallPairing_completeBasis_monomialBasis, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    simp only [eq_comm]
  exact DFunLike.congr_fun heq f

theorem hallPairing_monomialBasis_eq_completeCoeff (n : ℕ) (ν : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) :
    hallPairing n (monomialBasis RationalFunction n ν) f = (completeBasis RationalFunction n).repr f ν := by
  classical
  have heq : hallPairing n (monomialBasis RationalFunction n ν) = (completeBasis RationalFunction n).coord ν := by
    apply (completeBasis RationalFunction n).ext
    intro μ
    rw [hallPairing_monomialBasis_completeBasis, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    simp only [eq_comm]
  exact DFunLike.congr_fun heq f

end LeanSF.CoefficientField
