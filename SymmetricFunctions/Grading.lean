module

public import SymmetricFunctions.Stable
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Symmetric-function degree

The weight of the elementary-coordinate variable `X i = e_(i+1)` is `i+1`.
Thus `degree` and `IsHomogeneous` refer to the usual degree of symmetric
functions, not to ordinary total degree in the elementary generators.
Every function is the finite sum of its weighted homogeneous components.

Over a commutative ring, an alphabet of size at least `d` detects equality of
functions of degree at most `d`.  This is a bounded statement, not global
injectivity of a fixed finite specialization.
-/

@[expose] public section

namespace LeanSF.SymmetricFunction

/-- The weighted total degree with `e_(i+1)` of weight `i+1`. The zero function has degree `0` under
this natural-number-valued convention. -/
noncomputable def degree {R : Type*} [CommSemiring R] (f : SymmetricFunction R) : ℕ :=
  f.weightedTotalDegree Nat.succ

/-- The assertion that every nonzero elementary-coordinate monomial of `f` has weight `d`, with
weight `i+1` on `e_(i+1)`. The zero function satisfies this assertion for every `d`. -/
def IsHomogeneous {R : Type*} [CommSemiring R] (f : SymmetricFunction R) (d : ℕ) : Prop :=
  f.IsWeightedHomogeneous Nat.succ d

/-- The `R`-linear projection onto the component of symmetric-function degree `d`. -/
noncomputable def homogeneousComponent (R : Type*) [CommSemiring R] (d : ℕ) :
    SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  MvPolynomial.weightedHomogeneousComponent Nat.succ d

/-- The degree-`d` component is homogeneous of degree `d`, including when it is zero. -/
theorem homogeneousComponent_isHomogeneous (R : Type*) [CommSemiring R]
    (d : ℕ) (f : SymmetricFunction R) : IsHomogeneous (homogeneousComponent R d f) d :=
  MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := Nat.succ) d f

/-- Only finitely many homogeneous components of a stable symmetric function are nonzero. -/
theorem finite_homogeneousComponents (R : Type*) [CommSemiring R] (f : SymmetricFunction R) :
    (Function.support (fun d => homogeneousComponent R d f)).Finite :=
  MvPolynomial.weightedHomogeneousComponent_finsupp (w := Nat.succ) f

/-- Summing all weighted homogeneous components recovers the original stable function; the support
of this sum is finite. -/
theorem sum_homogeneousComponents (R : Type*) [CommSemiring R] (f : SymmetricFunction R) :
    (finsum fun d => homogeneousComponent R d f) = f :=
  MvPolynomial.sum_weightedHomogeneousComponent (w := Nat.succ) (φ := f)

/-- A function of degree at most `d` can involve only the elementary generators `e_1,...,e_d`. -/
theorem supportedBelow_of_degree_le {R : Type*} [CommSemiring R]
    {f : SymmetricFunction R} {d : ℕ} (hf : degree f ≤ d) : SupportedBelow d f := by
  intro i hi
  obtain ⟨s, hs, his⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
  have hw := Finsupp.le_weight_of_ne_zero' Nat.succ (Finsupp.mem_support_iff.mp his)
  exact Nat.lt_of_succ_le (hw.trans ((MvPolynomial.le_weightedTotalDegree Nat.succ hs).trans hf))

/-- Homogeneity of degree `d` implies the degree bound `degree f ≤ d`; the inequality also covers
the zero function. -/
theorem degree_le_of_isHomogeneous {R : Type*} [CommSemiring R]
    {f : SymmetricFunction R} {d : ℕ} (hf : IsHomogeneous f d) : degree f ≤ d := by
  apply Finset.sup_le
  intro s hs
  exact (hf (MvPolynomial.mem_support_iff.mp hs)).le

/-- The elementary function `e_k` has symmetric-function degree `k`, including `e_0 = 1`. -/
theorem elementary_isHomogeneous (R : Type*) [CommSemiring R] (k : ℕ) :
    IsHomogeneous (elementary R k) k := by
  cases k with
  | zero => exact MvPolynomial.isWeightedHomogeneous_one R Nat.succ
  | succ i => exact MvPolynomial.isWeightedHomogeneous_X R Nat.succ i

/-- Over a commutative ring, evaluation in `n ≥ d` ordinary letters detects equality among stable
functions of degree at most `d`. -/
theorem specialize_injOn_degree_le (R : Type*) [CommRing R] {d n : ℕ} (hdn : d ≤ n) :
    Set.InjOn (specialize R n) {f | degree f ≤ d} := by
  intro f hf g hg hfg
  exact specialize_injOn_supportedBelow R hdn
    (supportedBelow_of_degree_le hf) (supportedBelow_of_degree_le hg) hfg

/-- Recover a stable equality from equality in one alphabet of size at least the common degree
bound. -/
theorem eq_of_specialize_of_degree_le (R : Type*) [CommRing R]
    {d n : ℕ} (hdn : d ≤ n) {f g : SymmetricFunction R}
    (hf : degree f ≤ d) (hg : degree g ≤ d)
    (h : specialize R n f = specialize R n g) : f = g :=
  specialize_injOn_degree_le R hdn hf hg h

end LeanSF.SymmetricFunction
