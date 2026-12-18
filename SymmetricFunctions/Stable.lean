module

public import SymmetricFunctions.FiniteAlphabet
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Stable symmetric functions in elementary coordinates

`SymmetricFunction R` is the polynomial algebra `R[e_1,e_2,...]`, implemented
using `MvPolynomial`.  The generator `MvPolynomial.X i` denotes `e_(i+1)`,
not an ordinary alphabet letter.  Weighted symmetric-function degree is
introduced separately in `SymmetricFunctions.Grading`.

`specialize R n` sends these generators to actual elementary polynomials in
`n` letters.  Every finite symmetric polynomial lifts over a commutative ring,
but no fixed finite alphabet detects equality on the whole stable algebra.
The bounded-generator injectivity theorem states the needed bound explicitly.
-/

@[expose] public section

namespace LeanSF

/-- The stable algebra `R[e_1,e_2,...]`. Its polynomial variable `X i` represents `e_(i+1)`; it is
not the alphabet letter `x_i`. -/
abbrev SymmetricFunction (R : Type*) [CommSemiring R] := MvPolynomial ℕ R

namespace SymmetricFunction

/-- The stable elementary function `e_k`, with `e_0 = 1` and `e_(i+1) = X i` in elementary
coordinates. -/
noncomputable def elementary (R : Type*) [CommSemiring R] : ℕ → SymmetricFunction R
  | 0 => 1
  | i + 1 => MvPolynomial.X i

/-- The stable function `e_0` is the multiplicative identity. -/
@[simp] theorem elementary_zero (R : Type*) [CommSemiring R] : elementary R 0 = 1 := rfl

/-- Positive elementary functions are the chosen polynomial generators: `e_(i+1) = X i`. -/
@[simp] theorem elementary_succ (R : Type*) [CommSemiring R] (i : ℕ) :
    elementary R (i + 1) = MvPolynomial.X i := rfl

/-- The algebra homomorphism `f ↦ f(x_0,...,x_(n-1))`, characterized by sending stable `e_k` to
finite `e_k`. Its codomain retains the proof of symmetry. -/
noncomputable def specialize (R : Type*) [CommSemiring R] (n : ℕ) :
    SymmetricFunction R →ₐ[R] FiniteSymmetricPolynomial R n :=
  MvPolynomial.aeval (fun i => FiniteSymmetricPolynomial.elementary R n (i + 1))

/-- After forgetting the symmetry proof, finite specialization is evaluation of the elementary
generators at `MvPolynomial.esymm`. -/
theorem specialize_coe (R : Type*) [CommSemiring R] (n : ℕ) (f : SymmetricFunction R) :
    (specialize R n f).val =
      MvPolynomial.aeval (fun i => MvPolynomial.esymm (Fin n) R (i + 1)) f := by
  have h : (MvPolynomial.symmetricSubalgebra (Fin n) R).val.comp (specialize R n) =
      MvPolynomial.aeval (fun i => MvPolynomial.esymm (Fin n) R (i + 1)) := by
    ext i : 1
    simp only [AlgHom.comp_apply, specialize, MvPolynomial.aeval_X]
    rfl
  exact DFunLike.congr_fun h f

/-- Finite specialization sends stable `e_k` to the elementary symmetric polynomial of the same
degree in `n` letters. -/
@[simp] theorem specialize_elementary (R : Type*) [CommSemiring R] (n k : ℕ) :
    specialize R n (elementary R k) = FiniteSymmetricPolynomial.elementary R n k := by
  cases k <;> simp [elementary, specialize]

/-- An elementary function of index greater than the alphabet size specializes to zero. -/
theorem specialize_elementary_above (R : Type*) [CommSemiring R] {n k : ℕ} (hnk : n < k) :
    specialize R n (elementary R k) = 0 := by
  rw [specialize_elementary]
  apply Subtype.ext
  change MvPolynomial.esymm (Fin n) R k = 0
  rw [MvPolynomial.esymm_eq_multiset_esymm]
  exact Multiset.esymm_of_card_lt (by simpa using hnk)

/-- For a nontrivial coefficient semiring, specialization to any fixed `n` letters is not injective
on the whole stable algebra: it kills `e_(n+1)`. -/
theorem specialize_not_injective (R : Type*) [CommSemiring R] [Nontrivial R] (n : ℕ) :
    ¬ Function.Injective (specialize R n) := by
  intro h
  have hz : specialize R n (elementary R (n + 1)) = specialize R n 0 := by
    simpa only [map_zero] using specialize_elementary_above R (Nat.lt_succ_self n)
  have he := h hz
  exact MvPolynomial.X_ne_zero n (by simpa only [elementary_succ] using he)

/-- Two `R`-algebra homomorphisms from the stable algebra agree if they agree on every positive
elementary function. -/
theorem algHom_ext {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (f g : SymmetricFunction R →ₐ[R] A)
    (h : ∀ i, f (elementary R (i + 1)) = g (elementary R (i + 1))) : f = g := by
  ext i
  exact h i

/-- Embed a polynomial in the first `n` elementary generators into the stable algebra by sending
index `i : Fin n` to the generator `e_(i+1)`. -/
noncomputable def includeGenerators (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin n) R →ₐ[R] SymmetricFunction R :=
  MvPolynomial.rename Fin.val

/-- Specializing a polynomial in finitely many elementary generators is mathlib's
elementary-generator algebra map `esymmAlgHom`. -/
@[simp] theorem specialize_includeGenerators (R : Type*) [CommSemiring R]
    (n m : ℕ) (p : MvPolynomial (Fin n) R) :
    specialize R m (includeGenerators R n p) = MvPolynomial.esymmAlgHom (Fin m) R n p := by
  change MvPolynomial.aeval _ (MvPolynomial.rename _ p) = _
  rw [MvPolynomial.aeval_rename]
  rfl

/-- The condition that `f` involves only `e_1,...,e_n`. This bounds generator indices, not the
ordinary total degree of its elementary-coordinate polynomial. -/
def SupportedBelow {R : Type*} [CommSemiring R] (n : ℕ) (f : SymmetricFunction R) : Prop :=
  ∀ i ∈ f.vars, i < n

/-- A bound on the elementary generators remains valid when the bound is increased. -/
theorem supportedBelow_mono {R : Type*} [CommSemiring R] {n m : ℕ}
    (h : n ≤ m) {f : SymmetricFunction R} (hf : SupportedBelow n f) : SupportedBelow m f :=
  fun i hi => (hf i hi).trans_le h

/-- A stable function supported in `e_1,...,e_n` is the image of a polynomial indexed by `Fin n`
under `includeGenerators`. -/
theorem exists_includeGenerators {R : Type*} [CommSemiring R] {n : ℕ}
    {f : SymmetricFunction R} (hf : SupportedBelow n f) :
    ∃ p : MvPolynomial (Fin n) R, includeGenerators R n p = f := by
  apply MvPolynomial.exists_rename_eq_of_vars_subset_range f Fin.val Fin.val_injective
  intro i hi
  exact ⟨⟨i, hf i hi⟩, rfl⟩

/-- Every stable symmetric function involves only finitely many elementary generators, so it has
some `SupportedBelow` bound. -/
theorem exists_support_bound {R : Type*} [CommSemiring R] (f : SymmetricFunction R) :
    ∃ n, SupportedBelow n f := by
  refine ⟨f.vars.sup id + 1, fun i hi => ?_⟩
  exact (Finset.le_sup (f := id) hi).trans_lt (Nat.lt_succ_self _)

/-- Over a commutative ring, specialization to `m` letters is injective on functions involving only
`e_1,...,e_n` when `n ≤ m`. -/
theorem specialize_injOn_supportedBelow (R : Type*) [CommRing R] {n m : ℕ} (hnm : n ≤ m) :
    Set.InjOn (specialize R m) {f | SupportedBelow n f} := by
  intro f hf g hg hfg
  obtain ⟨p, rfl⟩ := exists_includeGenerators hf
  obtain ⟨q, rfl⟩ := exists_includeGenerators hg
  apply congrArg (includeGenerators R n)
  apply MvPolynomial.esymmAlgHom_fin_injective R hnm
  simpa only [specialize_includeGenerators] using hfg

/-- Two stable functions over a commutative ring are equal exactly when all of their finite-alphabet
specializations are equal. -/
theorem eq_iff_specialize (R : Type*) [CommRing R] (f g : SymmetricFunction R) :
    f = g ↔ ∀ n, specialize R n f = specialize R n g := by
  constructor
  · rintro rfl n
    rfl
  · intro h
    obtain ⟨nf, hf⟩ := exists_support_bound f
    obtain ⟨ng, hg⟩ := exists_support_bound g
    exact specialize_injOn_supportedBelow R (n := max nf ng) (m := max nf ng) le_rfl
      (supportedBelow_mono (Nat.le_max_left _ _) hf)
      (supportedBelow_mono (Nat.le_max_right _ _) hg) (h _)

/-- Every symmetric polynomial in `n` letters over a commutative ring is the finite specialization
of a stable symmetric function. -/
theorem specialize_surjective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Surjective (specialize R n) := by
  intro f
  obtain ⟨p, hp⟩ := MvPolynomial.esymmAlgHom_fin_surjective R (n := n) (m := n) le_rfl f
  exact ⟨includeGenerators R n p, by simpa only [specialize_includeGenerators] using hp⟩

end SymmetricFunction
end LeanSF
