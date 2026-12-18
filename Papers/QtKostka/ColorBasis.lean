module

public import Papers.QtKostka.ColorParity

/-!
# The binary power basis and nonvanishing at the Hecke parameter

We keep the coefficient choices indexed by a finite set of columns, so that
every subset gives a genuine selection, with no repeated color at one index.
-/

@[expose] public section

namespace LeanSF.QtKostka

/-- The first two blocks of colors fit in the full cycle. -/
theorem twice_block_lt (n : ℕ) : 2 * colorBlock n < colorModulus n := by
  rw [colorModulus_eq]
  have := colorBlock_pos n
  omega

/-- The binary power basis of the actual quotient, indexed by its degree. -/
noncomputable def colorBasis (n : ℕ) :
    Module.Basis (Fin (2 * colorBlock n)) (ZMod 2) (ColorField n) :=
  (AdjoinRoot.powerBasis (colorPolynomial_irreducible n).ne_zero).basis.reindex
    (finCongr (colorPolynomial_natDegree n))

/-- The basis elements, in the order of their column colors. -/
theorem colorBasis_apply (n : ℕ) (i : Fin (2 * colorBlock n)) :
    colorBasis n i = tau n ^ i.val := by
  unfold colorBasis
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

/-- There is exactly one binary expansion in the indicated range. -/
theorem colorExpansion_unique {n : ℕ} (x : ColorField n) :
    ∃! e : Fin (2 * colorBlock n) → ZMod 2, (∑ i, e i • tau n ^ i.val) = x := by
  have eq (e : Fin (2 * colorBlock n) → ZMod 2) :
      (∑ i, e i • tau n ^ i.val) = (colorBasis n).equivFun.symm e := by
    rw [Module.Basis.equivFun_symm_apply]
    simp only [colorBasis_apply]
  simp only [eq]
  exact ⟨(colorBasis n).equivFun x, LinearEquiv.symm_apply_apply _ _,
    fun e he => (colorBasis n).equivFun.symm.injective
      (he.trans (LinearEquiv.symm_apply_apply _ _).symm)⟩

/-- Every field element is realized by a subset of colors below the degree. -/
theorem exists_color_subset {n : ℕ} (x : ColorField n) :
    ∃ s : Finset (Color n), (∀ z ∈ s, z.val < 2 * colorBlock n) ∧
      ∑ z ∈ s, tau n ^ z.val = x := by
  obtain ⟨e, he, _⟩ := colorExpansion_unique x
  let incl : Fin (2 * colorBlock n) ↪ Color n :=
    Fin.castLEEmb (twice_block_lt n).le
  refine ⟨(Finset.univ.filter fun i => e i = 1).map incl, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    exact i.isLt
  · rw [Finset.sum_map, Finset.sum_filter, ← he]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if e i = 1 then tau n ^ i.val else 0) = e i • tau n ^ i.val
    have binary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases binary (e i) with h | h <;> simp [h]

/-- A single selection of pairs realizes arbitrary independent coefficients.
The finite set of allowed indices can include the degree and cost cutoffs. -/
theorem exists_column_selection {n : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ColorField n) :
    ∃ U : Finset (ι × Color n),
      (∀ p ∈ U, p.1 ∈ s ∧ p.2.val < 2 * colorBlock n) ∧
      ∀ i ∈ s, ∑ z : Color n with (i, z) ∈ U, tau n ^ z.val = a i := by
  choose c hc hv using fun i => exists_color_subset (a i)
  let U := (s ×ˢ (Finset.univ : Finset (Color n))).filter fun p => p.2 ∈ c p.1
  refine ⟨U, ?_, ?_⟩
  · intro p hp
    obtain ⟨h, h'⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_product.mp h).1, hc p.1 p.2 h'⟩
  · intro i hi
    have e : Finset.univ.filter (fun z : Color n => (i, z) ∈ U) = c i := by
      ext z
      simp [U, hi]
    rw [e, hv]

/-- Equal powers with exponents in one cycle have equal exponents. -/
theorem tau_pow_injective (n : ℕ) :
    Function.Injective (fun z : Color n => tau n ^ z.val) :=
  fun i j h => Fin.ext ((tau_isPrimitiveRoot n).pow_inj i.isLt j.isLt h)

/-- All the numerator factors of the type A semisimplicity criterion are nonzero. -/
theorem hecke_numerator_ne_zero (n : ℕ) :
    (∏ i ∈ Finset.range n, (1 - tau n ^ (i + 1))) ≠ 0 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have := Finset.mem_range.mp hi
  have := twice_lt_colorModulus n
  exact sub_ne_zero.mpr
    ((tau_isPrimitiveRoot n).pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero i) (by omega)).symm

/-- Geometric sums give the numerator after clearing the common denominator. -/
theorem hecke_product_mul (n : ℕ) :
    (∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), tau n ^ j) * (1 - tau n) ^ n =
      ∏ i ∈ Finset.range n, (1 - tau n ^ (i + 1)) := by
  have h : (1 - tau n) ^ n = ∏ _i ∈ Finset.range n, (1 - tau n) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [h, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => geom_sum_mul_neg (tau n) (i + 1)

/-- The type A product is nonzero in the binary color field. -/
theorem hecke_product_ne_zero (n : ℕ) :
    (∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), tau n ^ j) ≠ 0 := by
  intro h
  exact hecke_numerator_ne_zero n (by rw [← hecke_product_mul, h, zero_mul])

/-- The specialized product in Example A.11 is nonzero. -/
theorem example_A11_nonzero :
    (tau 4 - tau 4 ^ 4) * (tau 4 ^ 5 - tau 4 ^ 4) * (tau 4 ^ 2 - tau 4 ^ 5) ≠ 0 := by
  let _ : Fact (Irreducible (colorPolynomial 4)) := ⟨colorPolynomial_irreducible 4⟩
  have h (i j : ℕ) (hi : i < colorModulus 4) (hj : j < colorModulus 4) (hij : i ≠ j) :
      tau 4 ^ i - tau 4 ^ j ≠ 0 :=
    sub_ne_zero.mpr fun e => hij ((tau_isPrimitiveRoot 4).pow_inj hi hj e)
  have h14 := h 1 4 (by decide) (by decide) (by decide)
  rw [pow_one] at h14
  exact mul_ne_zero (mul_ne_zero h14 (h 5 4 (by decide) (by decide) (by decide)))
    (h 2 5 (by decide) (by decide) (by decide))

end LeanSF.QtKostka
