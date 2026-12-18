module

public import SymmetricFunctions.PartitionMonomial
public import SymmetricFunctions.AlphabetRestriction

/-! All actual monomial symmetric polynomials are compatible with deleting arbitrary letters. -/

@[expose] public section

namespace LeanSF

def symOfExponent {σ : Type*} [DecidableEq σ] {n : ℕ} (s : σ →₀ ℕ) (hs : s.degree = n) :
    Sym σ n := ⟨s.toMultiset, (Finsupp.card_toMultiset s).trans hs⟩

theorem symOfExponent_exponent {σ : Type*} [DecidableEq σ] {n : ℕ}
    (s : σ →₀ ℕ) (hs : s.degree = n) : (symOfExponent s hs).val.toFinsupp = s :=
  Finsupp.toMultiset_toFinsupp s

theorem symExponent_map {σ τ : Type*} [DecidableEq σ] [DecidableEq τ] {n : ℕ}
    (a : Sym σ n) (f : σ → τ) : (a.map f).val.toFinsupp = a.val.toFinsupp.mapDomain f := by
  have h := Finsupp.toMultiset_map a.val.toFinsupp f
  rw [Multiset.toFinsupp_toMultiset] at h
  exact (congrArg Multiset.toFinsupp h).trans (Finsupp.toMultiset_toFinsupp _)

theorem coeff_msymm_eq_zero_of_degree_ne {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] {n : ℕ} (μ : Nat.Partition n) (s : σ →₀ ℕ) (hs : s.degree ≠ n) :
    (MvPolynomial.msymm σ R μ).coeff s = 0 := by
  by_contra h
  have hdeg : s.degree = n := by
    simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using (msymm_isHomogeneous μ h)
  exact hs hdeg

theorem killCompl_msymm {σ τ R : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    [CommSemiring R] {f : σ → τ} (hf : Function.Injective f) {n : ℕ} (μ : Nat.Partition n) :
    MvPolynomial.killCompl (R := R) hf (MvPolynomial.msymm τ R μ) = MvPolynomial.msymm σ R μ := by
  classical
  apply MvPolynomial.ext
  intro s
  rw [MvPolynomial.coeff_killCompl]
  by_cases hs : s.degree = n
  · let a := symOfExponent s hs
    have ha : a.val.toFinsupp = s := symOfExponent_exponent s hs
    have hleft := coeff_msymm_of_sym (R := R) (a.map f) μ
    have hright := coeff_msymm_of_sym (R := R) a μ
    rw [partition_ofSym_map_injective a f hf, symExponent_map, ha] at hleft
    rw [ha] at hright
    exact hleft.trans hright.symm
  · rw [coeff_msymm_eq_zero_of_degree_ne μ _ (by
      rw [Finsupp.degree_mapDomain]
      exact hs), coeff_msymm_eq_zero_of_degree_ne μ s hs]

end LeanSF
