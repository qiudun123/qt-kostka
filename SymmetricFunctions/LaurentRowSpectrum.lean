module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Order.WellFounded
public import Mathlib.Data.Finset.Sort
public import SymmetricFunctions.PartitionSpectralExponents
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## LaurentExponentSums -/

section

/-! Actual finite Laurent monomial sums recover injective exponent ranges and ordered exponent sequences. -/

@[expose] public section

namespace LeanSF

variable (R : Type*) [CommSemiring R]

theorem laurent_sum_T_node_coeff {ι : Type*} [Fintype ι] (f : ι → ℤ)
    (hf : Function.Injective f) (i : ι) :
    (∑ j : ι, (LaurentPolynomial.T (f j) : LaurentPolynomial R)).coeff (f i) = 1 := by
  classical
  simp [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, LaurentPolynomial.T_apply, hf.eq_iff]

theorem laurent_sum_T_coeff_eq_zero_of_not_range {ι : Type*} [Fintype ι]
    (f : ι → ℤ) (r : ℤ) (hr : r ∉ Set.range f) :
    (∑ j : ι, (LaurentPolynomial.T (f j) : LaurentPolynomial R)).coeff r = 0 := by
  classical
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, LaurentPolynomial.T_apply]
  apply Finset.sum_eq_zero
  intro j _
  exact ite_eq_right (fun hj => hr ⟨j, hj⟩)

theorem laurent_sum_T_range_eq [Nontrivial R] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℤ) (g : κ → ℤ) (hf : Function.Injective f) (hg : Function.Injective g)
    (h : (∑ i : ι, (LaurentPolynomial.T (f i) : LaurentPolynomial R)) =
      ∑ j : κ, (LaurentPolynomial.T (g j) : LaurentPolynomial R)) : Set.range f = Set.range g := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i, rfl⟩
    by_contra hn
    have hc := congrArg (fun P : LaurentPolynomial R => P.coeff (f i)) h
    rw [laurent_sum_T_node_coeff R f hf i, laurent_sum_T_coeff_eq_zero_of_not_range R g (f i) hn] at hc
    exact one_ne_zero hc
  · rintro _ ⟨j, rfl⟩
    by_contra hn
    have hc := congrArg (fun P : LaurentPolynomial R => P.coeff (g j)) h.symm
    rw [laurent_sum_T_node_coeff R g hg j, laurent_sum_T_coeff_eq_zero_of_not_range R f (g j) hn] at hc
    exact one_ne_zero hc

theorem strictMono_laurent_sum_T_eq_iff [Nontrivial R] {N : ℕ} (f g : Fin N → ℤ)
    (hf : StrictMono f) (hg : StrictMono g) :
    (∑ i : Fin N, (LaurentPolynomial.T (f i) : LaurentPolynomial R)) =
      (∑ i : Fin N, (LaurentPolynomial.T (g i) : LaurentPolynomial R)) ↔ f = g := by
  constructor
  · intro h
    exact (hf.range_inj_of_wellFoundedLT hg).mp
      (laurent_sum_T_range_eq R f g hf.injective hg.injective h)
  · intro h
    rw [h]

end LeanSF

end

/-! ## LaurentRowSpectrum -/

section

/-! The actual reciprocal row expressions separate all partitions over any integral-domain coefficient ring, using strictly ordered Laurent exponents. -/

@[expose] public section

namespace LeanSF

theorem laurent_one_sub_T_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    1 - (LaurentPolynomial.T 1 : LaurentPolynomial R) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have hh : (LaurentPolynomial.T 1 : LaurentPolynomial R) = LaurentPolynomial.T 0 :=
    h.symm.trans LaurentPolynomial.T_zero.symm
  have hc : (1 : R) = 0 := by
    simpa only [LaurentPolynomial.T_apply, ite_true, ite_eq_right (by decide : (0 : ℤ) ≠ 1)] using
      congrArg (fun P : LaurentPolynomial R => P.coeff 1) hh
  exact one_ne_zero hc

noncomputable def laurentRowSpectrum (R : Type*) [CommRing R] {n : ℕ}
    (μ : Nat.Partition n) (N : ℕ) : LaurentPolynomial R :=
  LaurentPolynomial.T (N : ℤ) + (1 - LaurentPolynomial.T 1) *
    ∑ i : Fin N, LaurentPolynomial.T (partitionSpectralExponent μ N i)

theorem laurentRowSpectrum_eq_imp (R : Type*) [CommRing R] [IsDomain R] {n N : ℕ}
    (μ ν : Nat.Partition n) (hμ : partitionLength μ ≤ N) (hν : partitionLength ν ≤ N)
    (h : laurentRowSpectrum R μ N = laurentRowSpectrum R ν N) : μ = ν := by
  unfold laurentRowSpectrum at h
  have hc := add_left_cancel h
  have hs := mul_left_cancel₀ (laurent_one_sub_T_ne_zero R) hc
  have he := (strictMono_laurent_sum_T_eq_iff R (partitionSpectralExponent μ N)
    (partitionSpectralExponent ν N) (partitionSpectralExponent_strictMono μ N)
    (partitionSpectralExponent_strictMono ν N)).mp hs
  exact partitionSpectralExponent_eq_imp μ ν hμ hν he

end LeanSF

end

