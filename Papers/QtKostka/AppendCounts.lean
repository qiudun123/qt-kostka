module

public import Papers.QtKostka.AppendForms
public import Papers.QtKostka.KeyIntervals

/-!
# Two different multiplicities and preservation of order

Make the coefficient test explicit in the binary extension field.
Two equal-size contents with only two different coordinates have
opposite signed discrepancies at those coordinates.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial
open scoped Classical symmDiff

variable {n : ℕ} {lam : Nat.Partition n} {L : ℕ} {y : Fin n → ℤ} {γ δ : Fin n → ℕ} {i j : Fin n}

/-- Every count is below the alphabet size if the word is shorter than that size. -/
theorem prefix_count_lt (hb : ∑ a, γ a < n) (i : Fin n) : γ i < n :=
  lt_of_le_of_lt (Finset.single_le_sum (f := γ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hb

/-- The coefficient test for every variable of the first form. -/
theorem prefix_power_ne_iff (hs : ∑ a, γ a = ∑ a, δ a) (hb : ∑ a, γ a < n) (i : Fin n) :
    tau n ^ δ i - tau n ^ γ i ≠ 0 ↔ γ i ≠ δ i := by
  rw [ne_eq, sub_eq_zero]
  exact not_congr ⟨fun h => ((tau_isPrimitiveRoot n).pow_inj
    (content_exponent_lt (hs ▸ hb) i) (content_exponent_lt hb i) h).symm,
    fun h => congrArg (tau n ^ ·) h.symm⟩

/-- At least two entries differ, including the cases where only one appended letter is used. -/
theorem two_different_counts (hs : ∑ a, γ a = ∑ a, δ a) (hne : γ ≠ δ) :
    ∃ i j, i ≠ j ∧ γ i ≠ δ i ∧ γ j ≠ δ j := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  by_contra! h
  have he := sum_eq_on_differences hs {i} (fun k hk =>
    h i k (Ne.symm (Finset.notMem_singleton.mp hk)) hi)
  exact hi (by simpa only [Finset.sum_singleton] using he)

/-- A pair of distinct coordinates with nonzero coefficients in the linear form. -/
theorem prefix_two_variables (hs : ∑ a, γ a = ∑ a, δ a) (hb : ∑ a, γ a < n)
    (hne : γ ≠ δ) :
    ∃ i j, i ≠ j ∧ tau n ^ δ i - tau n ^ γ i ≠ 0 ∧ tau n ^ δ j - tau n ^ γ j ≠ 0 := by
  obtain ⟨i,j,hij,hi,hj⟩ := two_different_counts hs hne
  exact ⟨i,j,hij,(prefix_power_ne_iff hs hb i).mpr hi,(prefix_power_ne_iff hs hb j).mpr hj⟩

/-- When the appended letter is the same, the second linear form has only one term. -/
theorem append_same_form {K : Type*} [Field K] (t : K) (γ δ : Fin n → ℕ) (i : Fin n) :
    appendDifference t γ δ i i = C (t ^ δ i - t ^ γ i) * X i := by
  rw [appendDifference,map_sub,sub_mul]

/-- The two signed differences are the same nonzero integer in opposite directions. -/
theorem two_count_balance (hs : ∑ a, γ a = ∑ a, δ a) (hij : i ≠ j)
    (ho : ∀ k, k ≠ i → k ≠ j → γ k = δ k) (hne : γ ≠ δ) :
    (γ i : ℤ) - δ i = (δ j : ℤ) - γ j ∧ (γ i : ℤ) - δ i ≠ 0 := by
  have he : γ i + γ j = δ i + δ j := by
    simpa [hij] using sum_eq_on_differences hs {i,j} (by
      intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
      exact ho k hk.1 hk.2)
  refine ⟨by omega,fun h => hne ?_⟩
  funext k
  by_cases hi : k = i
  · subst k; omega
  by_cases hj : k = j
  · subst k; omega
  exact ho k hi hj

/-- Removing both singleton differences gives exactly the same content. -/
theorem two_count_meet (hs : ∑ a, γ a = ∑ a, δ a) (hij : i ≠ j)
    (ho : ∀ k, k ≠ i → k ≠ j → γ k = δ k) (hi : γ i + 1 = δ i) :
    appendContent γ i = appendContent δ j := by
  have he := (two_count_balance hs hij ho (by intro h; rw [h] at hi; omega)).1
  funext k
  by_cases e : k = i
  · subst k; simp [appendContent,hij,hi]
  by_cases g : k = j
  · subst k; simp [appendContent,hij.symm]; omega
  simp [appendContent,e,g,ho k e g]


end LeanSF.QtKostka
