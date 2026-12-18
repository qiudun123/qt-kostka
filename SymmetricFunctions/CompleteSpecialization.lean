module

public import SymmetricFunctions.AlphabetSeries
public import SymmetricFunctions.Complete
public import SymmetricFunctions.Stability

/-!
# Complete functions in finite alphabets

Stable `h_k` specializes to the usual complete homogeneous polynomial in any
number of letters, with no alphabet-size bound.  The resulting polynomial is
homogeneous of degree `k` and is compatible with setting the first letter to
zero.  The statements use commutative rings, matching the integral recurrence
for `complete`; the empty alphabet and `k = 0` are included.
-/

@[expose] public section

namespace LeanSF.SymmetricFunction

/-- Specializing stable `h_k` in `n` letters, then forgetting the symmetry proof, gives mathlib's
complete homogeneous polynomial `hsymm`. There is no requirement that `n ≥ k`. -/
theorem specialize_complete (R : Type*) [CommRing R] (n k : ℕ) :
    (specialize R n (complete R k)).val = MvPolynomial.hsymm (Fin n) R k := by
  classical
  let f : SymmetricFunction R →ₐ[R] MvPolynomial (Fin n) R :=
    (MvPolynomial.symmetricSubalgebra (Fin n) R).val.comp (specialize R n)
  let e := AlphabetSeries.elementary
    (Finset.univ.val.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R))
  let h := PowerSeries.mk (fun j => f (complete R j))
  let h' := AlphabetSeries.complete (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)
  have hf (j : ℕ) : f (elementary R j) =
      (Finset.univ.val.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)).esymm j := by
    change (specialize R n (elementary R j)).val = _
    rw [specialize_elementary, FiniteSymmetricPolynomial.coe_elementary,
      MvPolynomial.esymm_eq_multiset_esymm]
  have heh : e * h = 1 := by
    apply PowerSeries.ext
    intro j
    simp only [PowerSeries.coeff_mul, e, h, AlphabetSeries.elementary,
      PowerSeries.coeff_mk, PowerSeries.coeff_one]
    have hc := congrArg f (elementary_complete_convolution R j)
    have hm : f (if j = 0 then 1 else 0) = if j = 0 then 1 else 0 := by
      split_ifs <;> simp only [map_one, map_zero]
    rw [hm] at hc
    simp only [map_sum, map_smul, map_mul, hf] at hc
    simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one,
      mul_assoc] using hc
  have heh' : e * h' = 1 := AlphabetSeries.elementary_complete _
  have hh : h = h' := by
    calc
      h = 1 * h := (one_mul h).symm
      _ = (h' * e) * h := by rw [mul_comm h' e, heh']
      _ = h' * (e * h) := mul_assoc _ _ _
      _ = h' := by rw [heh, mul_one]
  have hk := congrArg (PowerSeries.coeff k) hh
  simp only [h, h', AlphabetSeries.complete, PowerSeries.coeff_mk] at hk
  rw [AlphabetSeries.completeSum_X] at hk
  exact hk

end LeanSF.SymmetricFunction

namespace LeanSF.FiniteSymmetricPolynomial

/-- The finite complete homogeneous polynomial `h_k` in `n` ordinary letters is homogeneous of
degree `k`. -/
theorem hsymm_isHomogeneous (R : Type*) [CommRing R] (n k : ℕ) :
    (MvPolynomial.hsymm (Fin n) R k).IsHomogeneous k := by
  rw [← SymmetricFunction.specialize_complete]
  exact SymmetricFunction.specialize_isHomogeneous R (SymmetricFunction.complete_isHomogeneous R k) n

/-- Setting the first of `n+1` letters to zero sends finite `h_k` to `h_k` in the remaining `n`
letters. -/
theorem zeroFirst_hsymm (R : Type*) [CommRing R] (n k : ℕ) :
    zeroFirst R n (MvPolynomial.hsymm (Fin (n + 1)) R k) = MvPolynomial.hsymm (Fin n) R k := by
  rw [← SymmetricFunction.specialize_complete, ← coe_restrict,
    SymmetricFunction.restrict_specialize, SymmetricFunction.specialize_complete]

end LeanSF.FiniteSymmetricPolynomial
