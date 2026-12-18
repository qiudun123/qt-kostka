module

public import SymmetricFunctions.Grading

/-! The actual empty-alphabet augmentation and its exact weighted degree-zero and positive-degree behavior. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def zeroAlphabet (R : Type*) [CommSemiring R] : SymmetricFunction R →ₐ[R] R :=
  MvPolynomial.aeval (0 : ℕ → R)

theorem zeroAlphabet_eq_coeff_zero (R : Type*) [CommSemiring R] (f : SymmetricFunction R) :
    zeroAlphabet R f = f.coeff 0 := by
  simp only [zeroAlphabet, MvPolynomial.aeval_zero, Algebra.algebraMap_self, RingHom.id_apply,
    MvPolynomial.constantCoeff_eq]

@[simp] theorem zeroAlphabet_C (R : Type*) [CommSemiring R] (r : R) :
    zeroAlphabet R (MvPolynomial.C r) = r := by
  simp only [zeroAlphabet, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

theorem zeroAlphabet_of_isHomogeneous_pos (R : Type*) [CommSemiring R]
    {n : ℕ} {f : SymmetricFunction R} (hf : IsHomogeneous f n) (hn : 0 < n) :
    zeroAlphabet R f = 0 := by
  rw [zeroAlphabet_eq_coeff_zero]
  by_contra hc
  have h : (0 : ℕ) = n := by simpa only [map_zero] using hf hc
  omega

theorem homogeneousComponent_zero_eq_zeroAlphabet (R : Type*) [CommSemiring R]
    (f : SymmetricFunction R) : homogeneousComponent R 0 f = MvPolynomial.C (zeroAlphabet R f) := by
  rw [zeroAlphabet_eq_coeff_zero]
  exact MvPolynomial.weightedHomogeneousComponent_zero f (fun i => Nat.succ_ne_zero i)

theorem isHomogeneous_zero_eq_C (R : Type*) [CommSemiring R]
    {f : SymmetricFunction R} (hf : IsHomogeneous f 0) : f = MvPolynomial.C (zeroAlphabet R f) := by
  rw [← homogeneousComponent_zero_eq_zeroAlphabet]
  exact (MvPolynomial.weightedHomogeneousComponent_eq_self hf).symm

theorem zeroAlphabet_constantPart_isHomogeneous (R : Type*) [CommSemiring R]
    {n : ℕ} {f : SymmetricFunction R} (hf : IsHomogeneous f n) :
    IsHomogeneous (MvPolynomial.C (zeroAlphabet R f)) n := by
  cases n with
  | zero => rw [← isHomogeneous_zero_eq_C R hf]; exact hf
  | succ n =>
    rw [zeroAlphabet_of_isHomogeneous_pos R hf (Nat.succ_pos n), map_zero]
    exact MvPolynomial.isWeightedHomogeneous_zero R Nat.succ (n + 1)

end LeanSF.SymmetricFunction
