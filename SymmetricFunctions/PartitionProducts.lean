module

public import SymmetricFunctions.PartitionBasis
public import SymmetricFunctions.CompleteSpecialization

/-! Classical product semantics for the partition-indexed elementary and power bases. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem monomial_eq_multiset_prod_X (R : Type*) [CommSemiring R] (s : ℕ →₀ ℕ) :
    MvPolynomial.monomial s (1 : R) =
      (s.toMultiset.map (MvPolynomial.X : ℕ → MvPolynomial ℕ R)).prod := by
  symm
  refine s.induction ?_ ?_
  · simp
  · intro i k s _ _ ih
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add,
      Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.map_singleton,
      Multiset.prod_nsmul, Multiset.prod_singleton, ih,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]

noncomputable def elementaryProduct (R : Type*) [CommSemiring R] {n : ℕ} (μ : Nat.Partition n) :
    SymmetricFunction R := (μ.parts.map (elementary R)).prod

noncomputable def powerProduct (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n) :
    SymmetricFunction R := (μ.parts.map (powerSumAux R)).prod

theorem elementaryProduct_eq_monomial (R : Type*) [CommSemiring R] {n : ℕ} (μ : Nat.Partition n) :
    elementaryProduct R μ = MvPolynomial.monomial (partitionExponent μ) 1 := by
  rw [monomial_eq_multiset_prod_X, partitionExponent, Multiset.toFinsupp_toMultiset, Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro j hj
  have hpos := μ.parts_pos hj
  cases j with
  | zero => omega
  | succ j => simp only [elementary_succ, Function.comp_apply, Nat.pred_succ]

theorem elementaryBasis_eq_product (R : Type*) [CommSemiring R] (n : ℕ) (μ : Nat.Partition n) :
    (elementaryBasis R n μ).val = elementaryProduct R μ := by
  rw [elementaryBasis_coe, elementaryProduct_eq_monomial]

theorem elementaryProduct_isHomogeneous (R : Type*) [CommSemiring R] {n : ℕ} (μ : Nat.Partition n) :
    IsHomogeneous (elementaryProduct R μ) n := by
  rw [elementaryProduct_eq_monomial]
  exact MvPolynomial.isWeightedHomogeneous_monomial Nat.succ _ _ (partitionExponent_weight μ)

theorem powerSumAlgEquiv_elementaryProduct (R : Type*) [CommRing R] [Algebra ℚ R]
    {n : ℕ} (μ : Nat.Partition n) : powerSumAlgEquiv R (elementaryProduct R μ) = powerProduct R μ := by
  rw [elementaryProduct, map_multiset_prod, Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro j hj
  have hpos := μ.parts_pos hj
  cases j with
  | zero => omega
  | succ j => simp only [Function.comp_apply, elementary_succ, powerSumAlgEquiv_X]

theorem powerBasis_eq_product (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) (μ : Nat.Partition n) :
    (powerBasis R n μ).val = powerProduct R μ := by
  rw [powerBasis_coe, ← elementaryProduct_eq_monomial, powerSumAlgEquiv_elementaryProduct]

theorem specialize_elementaryProduct (R : Type*) [CommSemiring R] (m : ℕ)
    {n : ℕ} (μ : Nat.Partition n) :
    (specialize R m (elementaryProduct R μ)).val = MvPolynomial.esymmPart (Fin m) R μ := by
  let f : SymmetricFunction R →ₐ[R] MvPolynomial (Fin m) R :=
    (MvPolynomial.symmetricSubalgebra (Fin m) R).val.comp (specialize R m)
  change f (elementaryProduct R μ) = _
  rw [elementaryProduct, map_multiset_prod, Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro j _
  change (specialize R m (elementary R j)).val = _
  simp only [specialize_elementary, FiniteSymmetricPolynomial.coe_elementary]

theorem specialize_powerProduct (R : Type*) [CommRing R] (m : ℕ)
    {n : ℕ} (μ : Nat.Partition n) :
    (specialize R m (powerProduct R μ)).val = MvPolynomial.psumPart (Fin m) R μ := by
  let f : SymmetricFunction R →ₐ[R] MvPolynomial (Fin m) R :=
    (MvPolynomial.symmetricSubalgebra (Fin m) R).val.comp (specialize R m)
  change f (powerProduct R μ) = _
  rw [powerProduct, map_multiset_prod, Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro j hj
  exact specialize_powerSumAux R m j (μ.parts_pos hj)

end LeanSF.SymmetricFunction
