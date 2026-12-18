module

public import SymmetricFunctions.AugmentedAlgebraAction
public import SymmetricFunctions.MacdonaldConstants
public import Mathlib.Algebra.Algebra.Equiv
import all Mathlib.RingTheory.OreLocalization.Basic

/-!
# Theta operators with the full-space constant convention

For positive-degree input `g`, the operator is
`Theta_f g = Π (f[X/M] * Π⁻¹ g)`, where `M = (1-q)(1-t)`.
On constants it uses the augmentation of the parameter: `Theta_f 1 = f[0]`.
In particular, a positive homogeneous parameter kills constants, whereas
`Theta_1` is the identity.  The Pi-conjugation formula alone must not be used
on a nonzero constant input.

The augmentation construction makes `theta` an algebra homomorphism to the
endomorphism ring: multiplication of parameters corresponds to composition
of operators.  It is defined on arbitrary stable functions, not only on a
single homogeneous degree.
-/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- The full-space Theta action `f ↦ Theta_f` as an algebra homomorphism to linear endomorphisms. It
uses Pi-conjugated multiplication by `f[X/M]` on the augmentation ideal and the scalar `f[0]` on
constants. -/
@[expose] noncomputable def theta : Symmetric →ₐ[RationalFunction] Module.End RationalFunction Symmetric := by
  with_unfolding_all
    exact (macdonaldPi.conjAlgEquiv RationalFunction).toAlgHom.comp
      ((augmentationActionAlgHom (zeroAlphabet RationalFunction)).comp divideM.toAlgHom)

/-- The full-space definition of Theta in terms of Pi, `divideM`, and the augmentation action;
unlike the positive-degree shortcut, this formula applies to all inputs. -/
theorem theta_apply (f g : Symmetric) :
    theta f g = macdonaldPi
      (augmentationAction (zeroAlphabet RationalFunction) (divideM f) (macdonaldPi.symm g)) := by
  with_unfolding_all
    rfl

/-- On an input `g` with zero constant term, Theta is Pi-conjugated multiplication by the plethystic
parameter `f[X/M]`. -/
theorem theta_of_zeroAlphabet_eq_zero (f g : Symmetric) (hg : zeroAlphabet RationalFunction g = 0) :
    theta f g = macdonaldPi (divideM f * macdonaldPi.symm g) := by
  rw [theta_apply, augmentationAction_of_augmentation_zero _ _ _
    ((zeroAlphabet_macdonaldPi_symm g).trans hg)]

/-- For homogeneous `g` of positive degree, use `Theta_f g = Π(f[X/M] * Π⁻¹ g)`. The explicit
positivity hypothesis is essential for this shortcut. -/
theorem theta_of_isHomogeneous_pos (f : Symmetric) {g : Symmetric} {n : ℕ}
    (hg : IsHomogeneous g n) (hn : 0 < n) :
    theta f g = macdonaldPi (divideM f * macdonaldPi.symm g) :=
  theta_of_zeroAlphabet_eq_zero f g (zeroAlphabet_of_isHomogeneous_pos RationalFunction hg hn)

/-- On the constant input `1`, Theta returns the constant coefficient of its parameter: `Theta_f 1 =
f[0]` embedded in the stable algebra. -/
theorem theta_one_input (f : Symmetric) :
    theta f 1 = MvPolynomial.C (zeroAlphabet RationalFunction f) := by
  rw [theta_apply, macdonaldPi_symm_one, augmentationAction_one_input]
  change macdonaldPi (MvPolynomial.C (zeroAlphabet RationalFunction (divideM f))) = _
  rw [macdonaldPi_C, zeroAlphabet_divideM]

/-- A homogeneous parameter of positive degree has `Theta_f 1 = 0`, in accordance with the
augmentation convention. -/
theorem theta_pos_one_input {f : Symmetric} {k : ℕ} (hf : IsHomogeneous f k) (hk : 0 < k) :
    theta f 1 = 0 := by
  rw [theta_one_input, zeroAlphabet_of_isHomogeneous_pos RationalFunction hf hk, map_zero]

/-- On a scalar input `r`, the operator returns `r * f[0]` as a constant stable function. -/
theorem theta_C_input (f : Symmetric) (r : RationalFunction) :
    theta f (MvPolynomial.C r) = r • MvPolynomial.C (zeroAlphabet RationalFunction f) := by
  with_unfolding_all
    have hC : (MvPolynomial.C r : Symmetric) = r • (1 : Symmetric) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [hC, map_smul, theta_one_input]

/-- A parameter of degree `k` sends a homogeneous input of degree `n` to degree `k+n`; zero output
also satisfies this assertion, covering the constant-input branch. -/
theorem theta_isHomogeneous {f g : Symmetric} {k n : ℕ}
    (hf : IsHomogeneous f k) (hg : IsHomogeneous g n) : IsHomogeneous (theta f g) (k + n) := by
  with_unfolding_all
    cases n with
    | zero =>
      rw [isHomogeneous_zero_eq_C RationalFunction hg, theta_C_input]
      exact (homogeneousSubmodule RationalFunction k).smul_mem _
        (zeroAlphabet_constantPart_isHomogeneous RationalFunction hf)
    | succ n =>
      rw [theta_of_isHomogeneous_pos f hg (Nat.succ_pos n)]
      exact macdonaldPi_isHomogeneous ((divideM_isHomogeneous hf).mul (macdonaldPi_symm_isHomogeneous hg))

/-- Theta parameters multiply under composition: `Theta_f (Theta_h g) = Theta_(f*h) g` for all
inputs, including constants. -/
theorem theta_comp (f h g : Symmetric) : theta f (theta h g) = theta (f * h) g := by
  rw [map_mul, Module.End.mul_apply]

/-- Theta operators with any two parameters commute, since their parameters belong to a commutative
algebra. -/
theorem theta_commute (f h : Symmetric) : Commute (theta f) (theta h) := by
  change theta f * theta h = theta h * theta f
  rw [← map_mul, ← map_mul, mul_comm]

end LeanSF.CoefficientField
