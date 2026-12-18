module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Reverse

/-! Bounded reflection of actual nodal polynomials gives geometric factors. -/

@[expose] public section

namespace LeanSF.FiniteKernel

variable {R ι : Type*} [CommRing R] [DecidableEq ι]

noncomputable def geometricPolynomial (s : Finset ι) (u : ι → R) : Polynomial R :=
  ∏ i ∈ s, (1 - Polynomial.C (u i) * Polynomial.X)

theorem reflect_finset_sum (s : Finset ι) (f : ι → Polynomial R) (N : ℕ) :
    Polynomial.reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.reflect N (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Polynomial.reflect_add, ih, Finset.sum_insert hi]

theorem reflect_succ_of_natDegree_le (P : Polynomial R) (N : ℕ) (hP : P.natDegree ≤ N) :
    Polynomial.reflect (N + 1) P = Polynomial.X * Polynomial.reflect N P := by
  have h := Polynomial.reflect_mul (1 : Polynomial R) P (F := 1) (G := N) (by simp) hP
  simpa only [one_mul, Polynomial.reflect_one, pow_one, Nat.add_comm] using h

theorem reflect_nodal [Nontrivial R] (s : Finset ι) (u : ι → R) :
    Polynomial.reflect s.card (Lagrange.nodal s u) = geometricPolynomial s u := by
  induction s using Finset.induction_on with
  | empty => simp [geometricPolynomial]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Lagrange.nodal_insert_eq_nodal hi]
    rw [Nat.add_comm s.card 1, Polynomial.reflect_mul _ _ (F := 1) (G := s.card)
      (by simp) (by simp only [Lagrange.natDegree_nodal, le_refl])]
    rw [Polynomial.reflect_sub, Polynomial.reflect_one_X, Polynomial.reflect_C, pow_one, ih]
    simp only [geometricPolynomial, Finset.prod_insert hi]

theorem reflect_nodal_erase [Nontrivial R] (s : Finset ι) (u : ι → R) (i : ι) (hi : i ∈ s) :
    Polynomial.reflect s.card (Lagrange.nodal (s.erase i) u) =
      Polynomial.X * geometricPolynomial (s.erase i) u := by
  have hc : (s.erase i).card + 1 = s.card := by
    rw [Finset.card_erase_of_mem hi]
    have hp := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  rw [← hc, reflect_succ_of_natDegree_le _ _ (by simp only [Lagrange.natDegree_nodal, le_refl]),
    reflect_nodal]

end LeanSF.FiniteKernel
