module

public import SymmetricFunctions.DyckRankCommutator
public import SymmetricFunctions.DyckSeedFirstOrder
public import Mathlib.RingTheory.MvPowerSeries.Basic

/-! The actual coefficient recursion of e16.7, ordered by parameter degree and mark count. -/

@[expose] public section

namespace LeanSF.CoefficientField.DyckPolynomial

open SymmetricFunction

noncomputable def deformedFCoeff : (j m k l : ℕ) → Level j
  | 0, m, k, l => if m + k + l = 0 then 1 else 0
  | j + 1, m, k, l =>
      raiseStar j (deformedFCoeff j m k l)
        - (if hk : 0 < k then
            MvPolynomial.X 0 * deformedFCoeff (j + 1) m (k - 1) l else 0)
        - (if hl : 0 < l then
            MvPolynomial.X 0 * deformedFCoeff (j + 1) m k (l - 1) else 0)
        - (if hkl : 0 < k ∧ 0 < l then
            MvPolynomial.X 0 ^ 2 * deformedFCoeff (j + 1) m (k - 1) (l - 1) else 0)
        - (if hm : 0 < m then
            MvPolynomial.X 0 * rankAction j (deformedFCoeff (j + 1) (m - 1) k l) else 0)
        + (if hkl : 0 < k ∧ 0 < l then
            MvPolynomial.X 0 * rankAction j
              (MvPolynomial.X (Fin.last j) *
                deformedFCoeff (j + 1) m (k - 1) (l - 1)) else 0)
termination_by j m k l => (m + k + l, j)
decreasing_by all_goals simp_wf; omega

@[simp] theorem deformedFCoeff_zero_marks (m k l : ℕ) :
    deformedFCoeff 0 m k l = if m + k + l = 0 then 1 else 0 := by
  rw [deformedFCoeff]

@[simp] theorem deformedFCoeff_constant (j : ℕ) : deformedFCoeff j 0 0 0 = 1 := by
  induction j with
  | zero => simp only [deformedFCoeff_zero_marks, Nat.zero_add, ite_true]
  | succ j ih =>
    rw [deformedFCoeff]
    simp only [Nat.lt_irrefl, and_self, ↓reduceDIte, ih, map_one,
      add_zero]
    apply MvPolynomial.ext
    intro d
    simp only [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, sub_zero]

theorem deformedFCoeff_recursion (j m k l : ℕ) :
    deformedFCoeff (j + 1) m k l =
      raiseStar j (deformedFCoeff j m k l)
        - (if 0 < k then MvPolynomial.X 0 * deformedFCoeff (j + 1) m (k - 1) l else 0)
        - (if 0 < l then MvPolynomial.X 0 * deformedFCoeff (j + 1) m k (l - 1) else 0)
        - (if 0 < k ∧ 0 < l then
            MvPolynomial.X 0 ^ 2 * deformedFCoeff (j + 1) m (k - 1) (l - 1) else 0)
        - (if 0 < m then
            MvPolynomial.X 0 * rankAction j (deformedFCoeff (j + 1) (m - 1) k l) else 0)
        + (if 0 < k ∧ 0 < l then
            MvPolynomial.X 0 * rankAction j
              (MvPolynomial.X (Fin.last j) *
                deformedFCoeff (j + 1) m (k - 1) (l - 1)) else 0) := by
  rw [deformedFCoeff]
  simp only [dite_eq_ite]

theorem deformedFCoeff_equation (j m k l : ℕ) :
    deformedFCoeff (j + 1) m k l
        + (if 0 < k then MvPolynomial.X 0 * deformedFCoeff (j + 1) m (k - 1) l else 0)
        + (if 0 < l then MvPolynomial.X 0 * deformedFCoeff (j + 1) m k (l - 1) else 0)
        + (if 0 < k ∧ 0 < l then
            MvPolynomial.X 0 ^ 2 * deformedFCoeff (j + 1) m (k - 1) (l - 1) else 0) =
      raiseStar j (deformedFCoeff j m k l)
        - (if 0 < m then
            MvPolynomial.X 0 * rankAction j (deformedFCoeff (j + 1) (m - 1) k l) else 0)
        + (if 0 < k ∧ 0 < l then
            MvPolynomial.X 0 * rankAction j
              (MvPolynomial.X (Fin.last j) *
                deformedFCoeff (j + 1) m (k - 1) (l - 1)) else 0) := by
  rw [deformedFCoeff_recursion]
  apply MvPolynomial.ext
  intro d
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub]
  abel

theorem deformedFCoeff_unique (F : (j m k l : ℕ) → Level j)
    (h0 : ∀ m k l, F 0 m k l = if m + k + l = 0 then 1 else 0)
    (hs : ∀ j m k l, F (j + 1) m k l =
      raiseStar j (F j m k l)
        - (if 0 < k then MvPolynomial.X 0 * F (j + 1) m (k - 1) l else 0)
        - (if 0 < l then MvPolynomial.X 0 * F (j + 1) m k (l - 1) else 0)
        - (if 0 < k ∧ 0 < l then
            MvPolynomial.X 0 ^ 2 * F (j + 1) m (k - 1) (l - 1) else 0)
        - (if 0 < m then
            MvPolynomial.X 0 * rankAction j (F (j + 1) (m - 1) k l) else 0)
        + (if 0 < k ∧ 0 < l then
            MvPolynomial.X 0 * rankAction j
              (MvPolynomial.X (Fin.last j) * F (j + 1) m (k - 1) (l - 1)) else 0))
    (j m k l : ℕ) : F j m k l = deformedFCoeff j m k l := by
  cases j with
  | zero => rw [h0, deformedFCoeff_zero_marks]
  | succ j =>
    rw [hs, deformedFCoeff_recursion]
    have ep := deformedFCoeff_unique F h0 hs j m k l
    have ek : (if 0 < k then MvPolynomial.X 0 * F (j + 1) m (k - 1) l else 0) =
        (if 0 < k then MvPolynomial.X 0 * deformedFCoeff (j + 1) m (k - 1) l else 0) := by
      split_ifs with hk
      · rw [deformedFCoeff_unique F h0 hs (j + 1) m (k - 1) l]
      · rfl
    have el : (if 0 < l then MvPolynomial.X 0 * F (j + 1) m k (l - 1) else 0) =
        (if 0 < l then MvPolynomial.X 0 * deformedFCoeff (j + 1) m k (l - 1) else 0) := by
      split_ifs with hl
      · rw [deformedFCoeff_unique F h0 hs (j + 1) m k (l - 1)]
      · rfl
    have ekl : (if 0 < k ∧ 0 < l then
          MvPolynomial.X 0 ^ 2 * F (j + 1) m (k - 1) (l - 1) else 0) =
        (if 0 < k ∧ 0 < l then
          MvPolynomial.X 0 ^ 2 * deformedFCoeff (j + 1) m (k - 1) (l - 1) else 0) := by
      split_ifs with hkl
      · rw [deformedFCoeff_unique F h0 hs (j + 1) m (k - 1) (l - 1)]
      · rfl
    have ea : (if 0 < m then
          MvPolynomial.X 0 * rankAction j (F (j + 1) (m - 1) k l) else 0) =
        (if 0 < m then
          MvPolynomial.X 0 * rankAction j (deformedFCoeff (j + 1) (m - 1) k l) else 0) := by
      split_ifs with hm
      · rw [deformedFCoeff_unique F h0 hs (j + 1) (m - 1) k l]
      · rfl
    have er : (if 0 < k ∧ 0 < l then
          MvPolynomial.X 0 * rankAction j
            (MvPolynomial.X (Fin.last j) * F (j + 1) m (k - 1) (l - 1)) else 0) =
        (if 0 < k ∧ 0 < l then
          MvPolynomial.X 0 * rankAction j
            (MvPolynomial.X (Fin.last j) *
              deformedFCoeff (j + 1) m (k - 1) (l - 1)) else 0) := by
      split_ifs with hkl
      · rw [deformedFCoeff_unique F h0 hs (j + 1) m (k - 1) (l - 1)]
      · rfl
    rw [ep, ek, el, ekl, ea, er]
termination_by (m + k + l, j)
decreasing_by all_goals omega

theorem deformedFCoeff_swap (j m k l : ℕ) :
    deformedFCoeff j m k l = deformedFCoeff j m l k := by
  symm
  apply deformedFCoeff_unique (fun j m k l => deformedFCoeff j m l k) ?_ ?_ j m k l
  · intro m k l
    rw [deformedFCoeff_zero_marks, show m + l + k = m + k + l by omega]
  · intro j m k l
    rw [deformedFCoeff_recursion]
    simp only [and_comm]
    apply MvPolynomial.ext
    intro d
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub]
    abel

theorem deformedFCoeff_r_first (j : ℕ) :
    deformedFCoeff j 0 1 0 = deformedFirstOrder j := by
  induction j with
  | zero => rw [deformedFCoeff_zero_marks, deformedFirstOrder_zero]; rfl
  | succ j ih =>
    rw [deformedFCoeff_recursion, deformedFirstOrder_recursion]
    simp only [Nat.zero_lt_one, Nat.lt_irrefl, and_false, ↓reduceIte,
      Nat.sub_self, deformedFCoeff_constant, ih, mul_one]
    apply MvPolynomial.ext
    intro d
    simp only [MvPolynomial.coeff_sub,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, sub_zero, add_zero]

theorem deformedFCoeff_s_first (j : ℕ) :
    deformedFCoeff j 0 0 1 = deformedFirstOrder j := by
  rw [deformedFCoeff_swap, deformedFCoeff_r_first]

noncomputable def deformedSeedCoeff (j m k l : ℕ) : Level j :=
  (-1 : RationalFunction) ^ j • ((∏ i : Fin j, MvPolynomial.X i) * deformedFCoeff j m k l)

@[simp] theorem deformedSeedCoeff_constant (j : ℕ) :
    deformedSeedCoeff j 0 0 0 = (-1 : RationalFunction) ^ j • ∏ i : Fin j, MvPolynomial.X i := by
  rw [deformedSeedCoeff, deformedFCoeff_constant, mul_one]

theorem lowerAll_deformedSeedCoeff_constant (j : ℕ) :
    lowerAll j (deformedSeedCoeff j 0 0 0) =
      modifiedMacdonald (Nat.Partition.indiscrete j) := by
  rw [deformedSeedCoeff_constant, lowerAll_signed_product]

theorem deformedSeedCoeff_r_first (j : ℕ) :
    deformedSeedCoeff j 0 1 0 = seedFirstOrder j := by
  rw [deformedSeedCoeff, deformedFCoeff_r_first, deformedFirstOrder, seedFirstOrder,
    markedMonomial_smul, markedMonomial_eq_product, map_one, one_mul,
    mul_smul_comm, mul_comm (∏ i : Fin j, MvPolynomial.X i) (-markedSum j)]
  have hn (F G : Level j) : (-F) * G = -(F * G) := by
    classical
    apply MvPolynomial.ext
    intro d
    simp only [MvPolynomial.coeff_mul, MvPolynomial.coeff_neg]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    exact neg_mul (F.coeff e.1) (G.coeff e.2)
  rw [hn]
  exact smul_neg _ _

theorem deformedSeedCoeff_s_first (j : ℕ) :
    deformedSeedCoeff j 0 0 1 = seedFirstOrder j := by
  rw [deformedSeedCoeff, deformedFCoeff_swap]
  exact deformedSeedCoeff_r_first j

theorem lowerAll_deformedSeedCoeff_r_first (j : ℕ) :
    lowerAll j (deformedSeedCoeff j 0 1 0) =
      thetaElementary 1 (modifiedMacdonald (Nat.Partition.indiscrete j)) := by
  rw [deformedSeedCoeff_r_first, lowerAll_seedFirstOrder]

theorem lowerAll_deformedSeedCoeff_s_first (j : ℕ) :
    lowerAll j (deformedSeedCoeff j 0 0 1) =
      thetaElementary 1 (modifiedMacdonald (Nat.Partition.indiscrete j)) := by
  rw [deformedSeedCoeff_s_first, lowerAll_seedFirstOrder]

noncomputable def deformedFSeries (j : ℕ) : MvPowerSeries (Fin 3) (Level j) :=
  fun e => deformedFCoeff j (e 0) (e 1) (e 2)

noncomputable def deformedSeedSeries (j : ℕ) : MvPowerSeries (Fin 3) (Level j) :=
  fun e => deformedSeedCoeff j (e 0) (e 1) (e 2)

@[simp] theorem coeff_deformedFSeries (j : ℕ) (e : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff e (deformedFSeries j) = deformedFCoeff j (e 0) (e 1) (e 2) := rfl

@[simp] theorem coeff_deformedSeedSeries (j : ℕ) (e : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff e (deformedSeedSeries j) = deformedSeedCoeff j (e 0) (e 1) (e 2) := rfl

theorem deformedFSeries_zero_marks : deformedFSeries 0 = 1 := by
  apply MvPowerSeries.ext
  intro e
  rw [coeff_deformedFSeries, deformedFCoeff_zero_marks, MvPowerSeries.coeff_one]
  have hz : e 0 + e 1 + e 2 = 0 ↔ e = 0 := by
    constructor
    · intro h
      have h0 : e 0 = 0 := by omega
      have h1 : e 1 = 0 := by omega
      have h2 : e 2 = 0 := by omega
      apply Finsupp.ext
      intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · rintro rfl
      rfl
  simp only [hz]

@[simp] theorem deformedFSeries_constant (j : ℕ) :
    MvPowerSeries.constantCoeff (deformedFSeries j) = 1 :=
  deformedFCoeff_constant j

@[simp] theorem deformedSeedSeries_constant (j : ℕ) :
    MvPowerSeries.constantCoeff (deformedSeedSeries j) =
      (-1 : RationalFunction) ^ j • ∏ i : Fin j, MvPolynomial.X i :=
  deformedSeedCoeff_constant j

theorem coeff_parameter_mul {R : Type*} [Semiring R] (i : Fin 3)
    (e : Fin 3 →₀ ℕ) (F : MvPowerSeries (Fin 3) R) :
    MvPowerSeries.coeff e (MvPowerSeries.X i * F) =
      if 0 < e i then MvPowerSeries.coeff (e - Finsupp.single i 1) F else 0 := by
  simp only [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, one_mul,
    Finsupp.single_le_iff, Nat.succ_le_iff]

noncomputable def rankActionSeries (j : ℕ) (F : MvPowerSeries (Fin 3) (Level (j + 1))) :
    MvPowerSeries (Fin 3) (Level (j + 1)) := fun e => rankAction j (F e)

@[simp] theorem coeff_rankActionSeries (j : ℕ) (e : Fin 3 →₀ ℕ)
    (F : MvPowerSeries (Fin 3) (Level (j + 1))) :
    MvPowerSeries.coeff e (rankActionSeries j F) = rankAction j (MvPowerSeries.coeff e F) := rfl

theorem deformedFSeries_equation_expanded (j : ℕ) :
    deformedFSeries (j + 1)
        + MvPowerSeries.X 1 * (MvPowerSeries.C (MvPolynomial.X 0) * deformedFSeries (j + 1))
        + MvPowerSeries.X 2 * (MvPowerSeries.C (MvPolynomial.X 0) * deformedFSeries (j + 1))
        + MvPowerSeries.X 1 * (MvPowerSeries.X 2 *
            (MvPowerSeries.C (MvPolynomial.X 0 ^ 2) * deformedFSeries (j + 1))) =
      MvPowerSeries.map (raiseStar j).toRingHom (deformedFSeries j)
        - MvPowerSeries.X 0 *
            (MvPowerSeries.C (MvPolynomial.X 0) * rankActionSeries j (deformedFSeries (j + 1)))
        + MvPowerSeries.X 1 * (MvPowerSeries.X 2 *
            (MvPowerSeries.C (MvPolynomial.X 0) * rankActionSeries j
              (MvPowerSeries.C (MvPolynomial.X (Fin.last j)) * deformedFSeries (j + 1)))) := by
  apply MvPowerSeries.ext
  intro e
  simp [-map_pow, coeff_parameter_mul, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map]
  simpa only [ite_and] using deformedFCoeff_equation j (e 0) (e 1) (e 2)

theorem deformedFSeries_equation (j : ℕ) :
    (1 + MvPowerSeries.X 1 * MvPowerSeries.C (MvPolynomial.X 0)) *
        (1 + MvPowerSeries.X 2 * MvPowerSeries.C (MvPolynomial.X 0)) * deformedFSeries (j + 1) =
      MvPowerSeries.map (raiseStar j).toRingHom (deformedFSeries j)
        - MvPowerSeries.X 0 *
            (MvPowerSeries.C (MvPolynomial.X 0) * rankActionSeries j (deformedFSeries (j + 1)))
        + MvPowerSeries.X 1 * (MvPowerSeries.X 2 *
            (MvPowerSeries.C (MvPolynomial.X 0) * rankActionSeries j
              (MvPowerSeries.C (MvPolynomial.X (Fin.last j)) * deformedFSeries (j + 1)))) := by
  rw [← deformedFSeries_equation_expanded, map_pow]
  ring

end LeanSF.CoefficientField.DyckPolynomial
