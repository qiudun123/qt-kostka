module

public import SymmetricFunctions.FinitePrefixWeight
public import Mathlib.Order.Interval.Finset.Fin

/-! Strictly decreasing natural rank weights are the sum of all proper prefix indicators. Equality at the maximal prefix profile determines the full exponent. -/

@[expose] public section

namespace LeanSF

def rankWeight (N : ℕ) (i : Fin N) : ℕ :=
  ∑ k ∈ Finset.range N, subsetWeight (finitePrefix N k) i

theorem rankWeight_eq (N : ℕ) (i : Fin N) : rankWeight N i = N - 1 - i.val := by
  unfold rankWeight
  simp only [subsetWeight, finitePrefix, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.sum_boole]
  have hs : {k ∈ Finset.range N | i.val < k} = Finset.range N \ Finset.range (i.val + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
    omega
  rw [hs, Finset.card_sdiff_of_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt)),
    Finset.card_range, Finset.card_range]
  change N - (i.val + 1) = N - 1 - i.val
  omega

theorem rankWeight_lt_iff {N : ℕ} (i j : Fin N) : rankWeight N i < rankWeight N j ↔ j < i := by
  rw [rankWeight_eq, rankWeight_eq]
  have hi := i.isLt
  have hj := j.isLt
  change N - 1 - i.val < N - 1 - j.val ↔ j.val < i.val
  omega

theorem card_finitePrefix_val {N : ℕ} (i : Fin N) : (finitePrefix N i.val).card = i.val := by
  have h : finitePrefix N i.val = Finset.Iio i := by
    ext j
    simp only [finitePrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    rfl
  rw [h, Fin.card_Iio]

noncomputable def exponentPrefix {N : ℕ} (d : Fin N →₀ ℕ) (k : ℕ) : ℕ :=
  Finsupp.weight (subsetWeight (finitePrefix N k)) d

theorem weight_rankWeight {N : ℕ} (d : Fin N →₀ ℕ) :
    Finsupp.weight (rankWeight N) d = ∑ k ∈ Finset.range N, exponentPrefix d k := by
  simp only [Finsupp.weight_eq_sum, rankWeight, exponentPrefix, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem exponentPrefix_at_size {N : ℕ} (d : Fin N →₀ ℕ) : exponentPrefix d N = d.degree := by
  have hs : finitePrefix N N = Finset.univ := by
    ext i
    simp only [finitePrefix, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact i.isLt
  rw [exponentPrefix, weight_subsetWeight, hs]
  change (∑ i : Fin N, d i) = d.sum (fun _ r => r)
  exact (Finsupp.sum_fintype d (fun _ r => r) (fun _ => rfl)).symm

theorem exponentPrefix_succ {N : ℕ} (d : Fin N →₀ ℕ) (k : ℕ) (hk : k < N) :
    exponentPrefix d (k + 1) = exponentPrefix d k + d ⟨k, hk⟩ := by
  have hs : finitePrefix N (k + 1) = insert ⟨k, hk⟩ (finitePrefix N k) := by
    ext j
    simp only [finitePrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold exponentPrefix
  rw [weight_subsetWeight, weight_subsetWeight, hs,
    Finset.sum_insert (by simp [finitePrefix])]
  exact add_comm _ _

theorem exponentPrefix_injective {N : ℕ} (d e : Fin N →₀ ℕ)
    (h : ∀ k ≤ N, exponentPrefix d k = exponentPrefix e k) : d = e := by
  apply Finsupp.ext
  intro i
  have hs := h (i.val + 1) (Nat.succ_le_of_lt i.isLt)
  rw [exponentPrefix_succ d i.val i.isLt, exponentPrefix_succ e i.val i.isLt,
    h i.val (Nat.le_of_lt i.isLt)] at hs
  exact Nat.add_left_cancel hs

theorem exponent_eq_of_prefix_and_rank {N : ℕ} (d e : Fin N →₀ ℕ)
    (hd : d.degree = e.degree) (hp : ∀ k < N, exponentPrefix d k ≤ exponentPrefix e k)
    (hw : Finsupp.weight (rankWeight N) d = Finsupp.weight (rankWeight N) e) : d = e := by
  rw [weight_rankWeight, weight_rankWeight] at hw
  have he := (Finset.sum_eq_sum_iff_of_le (fun k hk => hp k (Finset.mem_range.mp hk))).mp hw
  apply exponentPrefix_injective d e
  intro k hk
  by_cases hk' : k < N
  · exact he k (Finset.mem_range.mpr hk')
  · have hkn : k = N := by omega
    subst k
    rw [exponentPrefix_at_size, exponentPrefix_at_size, hd]

end LeanSF
