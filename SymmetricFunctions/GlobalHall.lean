module

public import SymmetricFunctions.BasisDiagonalForm
public import SymmetricFunctions.PowerExponentNorm
public import SymmetricFunctions.PowerBasisCoefficients
public import SymmetricFunctions.HallPairing
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The Hall scalar product on the stable algebra

Over a commutative `ℚ`-algebra, the ordinary Hall form is characterized by
`⟨p_λ,p_μ⟩ = δ_(λ,μ) z_λ`, where `z_λ = ∏_r r^(m_r) m_r!`.
`hallForm` transports this diagonal form from power coordinates to the
elementary-coordinate model using `powerSumAlgEquiv`.

`powerCoordinateHallForm` acts directly on a polynomial algebra interpreted
as power coordinates; despite the same underlying polynomial type, it is
not the Hall form in elementary coordinates.  Distinct homogeneous degrees
are orthogonal.  Over `RationalFunction`, restriction to one degree is the
existing `hallPairing`, rather than an additional scalar-product convention.
-/

@[expose] public section

open Module

namespace LeanSF.SymmetricFunction

/-- The basis of power-sum monomials `∏_i p_(i+1)^(s i)` in the stable algebra over a commutative
`ℚ`-algebra. -/
noncomputable def powerMonomialBasis (R : Type*) [CommRing R] [Algebra ℚ R] :
    Basis (ℕ →₀ ℕ) R (SymmetricFunction R) :=
  (MvPolynomial.basisMonomials ℕ R).map (powerSumAlgEquiv R).toLinearEquiv

/-- Express a power-sum basis vector by applying `powerSumAlgEquiv` to the elementary-coordinate
monomial with exponent `s`. -/
theorem powerMonomialBasis_apply (R : Type*) [CommRing R] [Algebra ℚ R] (s : ℕ →₀ ℕ) :
    powerMonomialBasis R s = powerSumAlgEquiv R (MvPolynomial.monomial s 1) := by
  rw [powerMonomialBasis, Basis.map_apply, MvPolynomial.coe_basisMonomials]
  rfl

/-- The power-sum coordinate of `f` at exponent `s` is the monomial coefficient of `s` after
applying the inverse power-coordinate equivalence. -/
theorem powerMonomialBasis_repr (R : Type*) [CommRing R] [Algebra ℚ R]
    (f : SymmetricFunction R) (s : ℕ →₀ ℕ) :
    (powerMonomialBasis R).repr f s = ((powerSumAlgEquiv R).symm f).coeff s := rfl

/-- The diagonal bilinear form on power-coordinate polynomials with monomial norm `powerExponentZ s
= ∏_r r^(m_r) m_r!`. Use `hallForm` for functions stored in elementary coordinates. -/
noncomputable def powerCoordinateHallForm (R : Type*) [CommSemiring R] :
    LinearMap.BilinForm R (MvPolynomial ℕ R) :=
  basisDiagonalForm (MvPolynomial.basisMonomials ℕ R) (fun s => (powerExponentZ s : R))

/-- Pairing a power-coordinate basis monomial on the left extracts the matching coefficient on the
right, multiplied by its `z`-norm. -/
theorem powerCoordinateHallForm_monomial_left (R : Type*) [CommSemiring R]
    (s : ℕ →₀ ℕ) (f : MvPolynomial ℕ R) :
    powerCoordinateHallForm R (MvPolynomial.monomial s 1) f = (powerExponentZ s : R) * f.coeff s :=
  basisDiagonalForm_basis_left _ _ s f

/-- Pairing a power-coordinate basis monomial on the right extracts the matching coefficient on the
left, multiplied by its `z`-norm. -/
theorem powerCoordinateHallForm_monomial_right (R : Type*) [CommSemiring R]
    (f : MvPolynomial ℕ R) (s : ℕ →₀ ℕ) :
    powerCoordinateHallForm R f (MvPolynomial.monomial s 1) = f.coeff s * (powerExponentZ s : R) :=
  basisDiagonalForm_basis_right _ _ f s

/-- Two distinct power-coordinate monomials are orthogonal; a monomial has squared norm
`powerExponentZ s`. -/
theorem powerCoordinateHallForm_monomial (R : Type*) [CommSemiring R] (s t : ℕ →₀ ℕ) :
    powerCoordinateHallForm R (MvPolynomial.monomial s 1) (MvPolynomial.monomial t 1) =
      if s = t then (powerExponentZ s : R) else 0 := basisDiagonalForm_basis _ _ s t

/-- The diagonal power-coordinate Hall form is symmetric in its two arguments. -/
theorem powerCoordinateHallForm_isSymm (R : Type*) [CommSemiring R] :
    (powerCoordinateHallForm R).IsSymm := basisDiagonalForm_isSymm _ _

/-- The ordinary Hall scalar product on stable symmetric functions, obtained by changing to
power-sum coordinates and using the diagonal norms `z_λ`. Its coefficient ring is a commutative
`ℚ`-algebra. -/
noncomputable def hallForm (R : Type*) [CommRing R] [Algebra ℚ R] :
    LinearMap.BilinForm R (SymmetricFunction R) :=
  (powerCoordinateHallForm R).compl₁₂ (powerSumAlgEquiv R).symm.toLinearEquiv.toLinearMap
    (powerSumAlgEquiv R).symm.toLinearEquiv.toLinearMap

/-- Compute the ordinary Hall form by applying the inverse power-coordinate equivalence to both
arguments. -/
theorem hallForm_apply (R : Type*) [CommRing R] [Algebra ℚ R] (f g : SymmetricFunction R) :
    hallForm R f g = powerCoordinateHallForm R ((powerSumAlgEquiv R).symm f)
      ((powerSumAlgEquiv R).symm g) := rfl

/-- The ordinary Hall scalar product satisfies `⟨f,g⟩ = ⟨g,f⟩`. -/
theorem hallForm_isSymm (R : Type*) [CommRing R] [Algebra ℚ R] : (hallForm R).IsSymm :=
  ⟨fun f g => (powerCoordinateHallForm_isSymm R).eq ((powerSumAlgEquiv R).symm f)
    ((powerSumAlgEquiv R).symm g)⟩

/-- The power-sum monomial basis is Hall-orthogonal, with squared norm `powerExponentZ s`. -/
theorem hallForm_powerMonomialBasis (R : Type*) [CommRing R] [Algebra ℚ R] (s t : ℕ →₀ ℕ) :
    hallForm R (powerMonomialBasis R s) (powerMonomialBasis R t) =
      if s = t then (powerExponentZ s : R) else 0 := by
  rw [hallForm_apply, powerMonomialBasis_apply, powerMonomialBasis_apply,
    AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, powerCoordinateHallForm_monomial]

/-- The Hall scalar product is the finite coefficient sum `∑_s [p^s]f · z_s · [p^s]g`, using the
support of the first argument in power coordinates. -/
theorem hallForm_eq_sum (R : Type*) [CommRing R] [Algebra ℚ R] (f g : SymmetricFunction R) :
    hallForm R f g = ∑ s ∈ ((powerSumAlgEquiv R).symm f).support,
      ((powerSumAlgEquiv R).symm f).coeff s * (powerExponentZ s : R) *
        ((powerSumAlgEquiv R).symm g).coeff s := by
  rw [hallForm_apply]
  exact basisDiagonalForm_apply (MvPolynomial.basisMonomials ℕ R)
    (fun s => (powerExponentZ s : R)) ((powerSumAlgEquiv R).symm f) ((powerSumAlgEquiv R).symm g)

/-- Homogeneous stable functions of different symmetric-function degrees are orthogonal for the Hall
form. -/
theorem hallForm_homogeneous_orthogonal (R : Type*) [CommRing R] [Algebra ℚ R]
    {m n : ℕ} (hmn : m ≠ n) (f : homogeneousSubmodule R m) (g : homogeneousSubmodule R n) :
    hallForm R f.val g.val = 0 := by
  classical
  have heq : (hallForm R).compl₁₂ (homogeneousSubmodule R m).subtype
      (homogeneousSubmodule R n).subtype = 0 := by
    apply (powerBasis R m).ext
    intro μ
    apply (powerBasis R n).ext
    intro ν
    have hne : partitionExponent μ ≠ partitionExponent ν := by
      intro h
      have hw := congrArg (Finsupp.weight Nat.succ) h
      rw [partitionExponent_weight, partitionExponent_weight] at hw
      exact hmn hw
    change hallForm R (powerBasis R m μ).val (powerBasis R n ν).val = 0
    rw [hallForm_apply, powerBasis_coe, powerBasis_coe, AlgEquiv.symm_apply_apply,
      AlgEquiv.symm_apply_apply, powerCoordinateHallForm_monomial, ite_eq_right hne]
  exact LinearMap.congr_fun (LinearMap.congr_fun heq f) g

end LeanSF.SymmetricFunction

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- Restricting the full Hall form over `RationalFunction` to degree `n` gives exactly the existing
homogeneous `hallPairing n`. -/
theorem hallForm_restrict (n : ℕ) :
    (hallForm RationalFunction).compl₁₂ (homogeneousSubmodule RationalFunction n).subtype
      (homogeneousSubmodule RationalFunction n).subtype = hallPairing n := by
  classical
  apply (powerBasis RationalFunction n).ext
  intro μ
  apply (powerBasis RationalFunction n).ext
  intro ν
  change hallForm RationalFunction (powerBasis RationalFunction n μ).val
    (powerBasis RationalFunction n ν).val = hallPairing n (powerBasis RationalFunction n μ)
      (powerBasis RationalFunction n ν)
  rw [hallForm_apply, powerBasis_coe, powerBasis_coe, AlgEquiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply, powerCoordinateHallForm_monomial, hallPairing_powerBasis]
  simp only [(partitionExponent_injective n).eq_iff, powerExponentZ_partition, hallNorm]

/-- Evaluate the full Hall form on two degree-`n` functions using the homogeneous Hall pairing; the
two interfaces have the same normalization. -/
theorem hallForm_homogeneous (n : ℕ) (f g : homogeneousSubmodule RationalFunction n) :
    hallForm RationalFunction f.val g.val = hallPairing n f g :=
  LinearMap.congr_fun (LinearMap.congr_fun (hallForm_restrict n) f) g

end LeanSF.CoefficientField
