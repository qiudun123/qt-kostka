module

public import SymmetricFunctions.PartitionExponent
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Exact coefficients and homogeneous degree of actual monomial symmetric polynomials. -/

@[expose] public section

namespace LeanSF

theorem monomial_one_eq_multiset_prod_X {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (s : σ →₀ ℕ) : MvPolynomial.monomial s (1 : R) =
      (s.toMultiset.map (MvPolynomial.X : σ → MvPolynomial σ R)).prod := by
  symm
  refine s.induction ?_ ?_
  · simp
  · intro i k s _ _ ih
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add,
      Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.map_singleton,
      Multiset.prod_nsmul, Multiset.prod_singleton, ih,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]

theorem symExponent_injective {σ : Type*} [DecidableEq σ] {n : ℕ} :
    Function.Injective (fun a : Sym σ n => a.val.toFinsupp) := by
  intro a b hab
  exact Sym.ext (Multiset.toFinsupp.injective hab)

theorem symExponent_degree {σ : Type*} [DecidableEq σ] {n : ℕ} (a : Sym σ n) :
    a.val.toFinsupp.degree = n := by
  change a.val.toFinsupp.sum (fun _ k => k) = n
  calc
    _ = a.val.toFinsupp.toMultiset.card := (Finsupp.card_toMultiset _).symm
    _ = a.val.card := congrArg Multiset.card (Multiset.toFinsupp_toMultiset a.val)
    _ = n := a.property

theorem msymm_eq_sum_monomial {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
    {n : ℕ} (μ : Nat.Partition n) :
    MvPolynomial.msymm σ R μ = ∑ a : {a : Sym σ n // Nat.Partition.ofSym a = μ},
      MvPolynomial.monomial a.val.val.toFinsupp (1 : R) := by
  apply Finset.sum_congr rfl
  intro a _
  rw [monomial_one_eq_multiset_prod_X, Multiset.toFinsupp_toMultiset]

theorem coeff_msymm_of_sym {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
    {n : ℕ} (a : Sym σ n) (μ : Nat.Partition n) :
    (MvPolynomial.msymm σ R μ).coeff a.val.toFinsupp =
      if Nat.Partition.ofSym a = μ then 1 else 0 := by
  classical
  rw [msymm_eq_sum_monomial, MvPolynomial.coeff_sum]
  by_cases ha : Nat.Partition.ofSym a = μ
  · rw [ite_eq_left ha]
    rw [Finset.sum_eq_single (⟨a, ha⟩ : {a : Sym σ n // Nat.Partition.ofSym a = μ})]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro b _ hba
      have hne : a.val.toFinsupp ≠ b.val.val.toFinsupp := by
        intro heq
        exact hba (Subtype.ext (symExponent_injective heq.symm))
      rw [MvPolynomial.coeff_monomial]
      exact ite_eq_right (Ne.symm hne)
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  · rw [ite_eq_right ha]
    apply Finset.sum_eq_zero
    intro b _
    have hne : a.val.toFinsupp ≠ b.val.val.toFinsupp := by
      intro heq
      have hab : a = b.val := symExponent_injective heq
      exact ha (hab ▸ b.property)
    rw [MvPolynomial.coeff_monomial]
    exact ite_eq_right (Ne.symm hne)

theorem msymm_isHomogeneous {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
    {n : ℕ} (μ : Nat.Partition n) : (MvPolynomial.msymm σ R μ).IsHomogeneous n := by
  rw [msymm_eq_sum_monomial]
  apply MvPolynomial.IsHomogeneous.sum
  intro a _
  exact MvPolynomial.isHomogeneous_monomial 1 (symExponent_degree a.val)

end LeanSF
