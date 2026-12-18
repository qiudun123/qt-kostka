module

public import Papers.QtKostka.IncidenceTable

/-!
# Parity of actual incidence rows

A vanishing field value controls all colors on the line. A value of
one forces odd parity in the first row on that line. For the converse
direction of the oddness test only nonvanishing is needed.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Polynomial

variable {n : ℕ} {lam μ : Nat.Partition n} {S : Finset (TableColumn lam)}
  {r : TableLine lam}

/-- The generating polynomial of the actual integer row sums reduced modulo two. -/
noncomputable def linePolynomial (μ : Nat.Partition n) (S : Finset (TableColumn lam))
    (r : TableLine lam) : (ZMod 2)[X] :=
  ∑ c : Color n, C (rowBit μ S (r,c)) * X ^ c.val

/-- Each individual color is recovered at the indicated coefficient. -/
theorem linePolynomial_coeff (μ : Nat.Partition n) (S : Finset (TableColumn lam))
    (r : TableLine lam) (c : Color n) :
    (linePolynomial μ S r).coeff c.val = rowBit μ S (r,c) := by
  rw [linePolynomial, finsetSum_coeff, Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro b _ hb
    rw [coeff_C_mul_X_pow, ite_eq_right (fun he => hb (Fin.ext he.symm))]

/-- Lemma 5.9, with all three types and every individual placement of the manuscript. -/
def IncidenceParity : Prop :=
  ∀ (n : ℕ) (lam μ : Nat.Partition n) (s : ℤ) (S : Finset (TableColumn lam)),
    S ⊆ lowColumns lam s → ∀ (r : TableLine lam) (ε : ZMod 2),
      (∑ c : Color n, C ((∑ col ∈ S, incidence lam μ (r,c) col : ℕ) : ZMod 2) * X ^ c.val) =
        C ε * (1 + X ^ colorBlock n) ↔
          lineValue μ S r = AdjoinRoot.of (colorPolynomial n) ε

/-- The same equivalence holds without restricting the column costs. -/
theorem linePolynomial_iff (μ : Nat.Partition n) (S : Finset (TableColumn lam))
    (r : TableLine lam) (ε : ZMod 2) :
    linePolynomial μ S r = C ε * (1 + X ^ colorBlock n) ↔
      lineValue μ S r = AdjoinRoot.of (colorPolynomial n) ε :=
  rowParity_iff S (tableResidues μ r) ε

/-- Equation (81) at every allowed column selection. -/
theorem incidenceParity : IncidenceParity := by
  intro n lam μ s S _ r ε
  exact linePolynomial_iff μ S r ε

/-- Field value zero is equivalent to the entire group of rows being even. -/
theorem lineValue_eq_zero :
    lineValue μ S r = 0 ↔ ∀ c : Color n, rowBit μ S (r,c) = 0 := by
  have h := linePolynomial_iff μ S r 0
  rw [map_zero, map_zero, zero_mul] at h
  rw [← h]
  constructor
  · intro hp c
    rw [← linePolynomial_coeff, hp, coeff_zero]
  · intro he
    simp only [linePolynomial, he, map_zero, zero_mul, Finset.sum_const_zero]

/-- An odd first row forces a nonzero value in the field. -/
theorem lineValue_ne_zero_of_odd (h : rowBit μ S (r,zeroColor n) = 1) :
    lineValue μ S r ≠ 0 := by
  intro he
  exact one_ne_zero (h.symm.trans (lineValue_eq_zero.mp he _))

/-- Constant coefficient in the case of value one, using positivity of h. -/
theorem firstBit_of_lineValue_one (h : lineValue μ S r = 1) :
    rowBit μ S (r,zeroColor n) = 1 := by
  have hp := (linePolynomial_iff μ S r 1).mpr (h.trans (map_one _).symm)
  rw [← linePolynomial_coeff, hp, map_one, one_mul, coeff_add, coeff_X_pow]
  change (1 : (ZMod 2)[X]).coeff 0 + (if 0 = colorBlock n then 1 else 0) = 1
  rw [coeff_one_zero, ite_eq_right (colorBlock_pos n).ne, add_zero]

/-- Formula (82) is precisely the preceding-row parity requirement on the L and U flags. -/
theorem higherFlags_iff (w : OutputWord lam) :
    HigherFlags μ (descents μ w.val) S ↔
      ∀ (v : StandardWord n ⊕ UpperWord lam) (c : Color n),
        RowBefore (lam := lam) μ (.inr v,c) (.inl w,zeroColor n) →
          rowBit μ S (.inr v,c) = 0 := by
  simp only [HigherFlags, rowBefore_flag, lineValue_eq_zero]
  exact forall_congr' fun _ => ⟨fun h c hv => h hv c, fun h hv c => h c hv⟩

end LeanSF.QtKostka
