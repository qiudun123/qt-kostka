module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Symmetric polynomials in a finite alphabet

`FiniteSymmetricPolynomial R n` is the symmetric subalgebra of polynomials in
the ordinary letters indexed by `Fin n`.  Its elementary function is the
finite `e_k(x_0,...,x_(n-1))`, including `e_0 = 1`.  These definitions require
only a commutative semiring.  Alphabet bijections act by renaming letters.

The stable algebra is introduced in `SymmetricFunctions.Stable`; its variables
are elementary generators rather than the letters used here.
-/

@[expose] public section

namespace LeanSF

/-- The algebra of symmetric polynomials in `n` ordinary letters over `R`, realized as a subalgebra
of `MvPolynomial (Fin n) R`. -/
abbrev FiniteSymmetricPolynomial (R : Type*) [CommSemiring R] (n : ℕ) :=
  MvPolynomial.symmetricSubalgebra (Fin n) R

namespace FiniteSymmetricPolynomial

/-- The finite elementary symmetric polynomial `e_k` in `n` letters, together with its symmetry
proof. In particular, `k = 0` gives `1` and `k > n` gives the zero polynomial. -/
noncomputable def elementary (R : Type*) [CommSemiring R] (n k : ℕ) :
    FiniteSymmetricPolynomial R n :=
  ⟨MvPolynomial.esymm (Fin n) R k, MvPolynomial.esymm_isSymmetric (Fin n) R k⟩

/-- Forgetting the symmetry proof identifies finite `e_k` with mathlib's `MvPolynomial.esymm` in the
same alphabet. -/
@[simp] theorem coe_elementary (R : Type*) [CommSemiring R] (n k : ℕ) :
    (elementary R n k : MvPolynomial (Fin n) R) = MvPolynomial.esymm (Fin n) R k := rfl

/-- The degree-zero elementary polynomial is `1`, including in the empty alphabet. -/
@[simp] theorem elementary_zero (R : Type*) [CommSemiring R] (n : ℕ) :
    elementary R n 0 = 1 := by
  apply Subtype.ext
  exact MvPolynomial.esymm_zero (Fin n) R

/-- Transport a symmetric polynomial along a bijection of finite alphabets. The map renames ordinary
letters and fixes coefficients in `R`. -/
noncomputable def reindex (R : Type*) [CommSemiring R] {n m : ℕ} (e : Fin n ≃ Fin m) :
    FiniteSymmetricPolynomial R n ≃ₐ[R] FiniteSymmetricPolynomial R m :=
  MvPolynomial.renameSymmetricSubalgebra e

/-- Elementary symmetric polynomials are unchanged by a bijective renaming of the alphabet. -/
@[simp] theorem reindex_elementary (R : Type*) [CommSemiring R] {n m : ℕ}
    (e : Fin n ≃ Fin m) (k : ℕ) :
    reindex R e (elementary R n k) = elementary R m k := by
  apply Subtype.ext
  change MvPolynomial.rename e (MvPolynomial.esymm (Fin n) R k) = _
  exact MvPolynomial.rename_esymm (σ := Fin n) (R := R) k e

end FiniteSymmetricPolynomial
end LeanSF
