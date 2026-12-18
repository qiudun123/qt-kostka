module

public import Papers.QtKostka.ContentOrder
public import Papers.QtKostka.Content
import Mathlib.Algebra.BigOperators.Fin

/-!
# Prefix counts for interpolation words

Words here may have arbitrary length, including zero, over the alphabet
of size n. Taking the first a letters uses the positions strictly below a.
This convention keeps the zero and full prefix in the same definition.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n b : ℕ}

/-- The count vector of the prefix of length a. -/
def prefixContent (v : Fin b → Fin n) (a : ℕ) (k : Fin n) : ℕ :=
  ∑ p : Fin b, if p.val < a ∧ v p = k then 1 else 0

/-- The content of the whole word. -/
def wordContent (v : Fin b → Fin n) : Fin n → ℕ := prefixContent v b

/-- The word with an extra occurrence of i at the end. -/
def snocWord (v : Fin b → Fin n) (i : Fin n) : Fin (b+1) → Fin n :=
  Fin.snoc (α := fun _ => Fin n) v i

/-- The empty prefix has zero multiplicities. -/
theorem prefixContent_zero (v : Fin b → Fin n) : prefixContent v 0 = 0 := by
  ext k
  simp [prefixContent]

/-- The full count vector is the content convention used throughout the paper. -/
theorem wordContent_spec (v : Fin b → Fin n) : HasContent (wordContent v) v := by
  intro k
  rw [wordContent, prefixContent, Finset.card_filter]
  simp only [Fin.isLt, true_and]

/-- Appending one occurrence adds one to exactly one coordinate. -/
theorem sum_appendContent (γ : Fin n → ℕ) (i : Fin n) :
    (∑ k, appendContent γ i k) = (∑ k, γ k) + 1 := by
  have he (k) : appendContent γ i k = γ k + if k = i then 1 else 0 := by
    by_cases h : k = i <;> simp [appendContent, h]
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- More generally, the new letter determines the change between adjacent prefixes. -/
theorem prefixContent_succ (v : Fin b → Fin n) (i : Fin b) :
    prefixContent v (i.val+1) = appendContent (prefixContent v i.val) (v i) := by
  ext k
  have he (p : Fin b) :
      (if p.val < i.val + 1 ∧ v p = k then 1 else 0 : ℕ) =
        (if p.val < i.val ∧ v p = k then 1 else 0) +
        (if p = i then if v i = k then 1 else 0 else 0) := by
    by_cases h : p = i
    · subst p
      simp
    · have hv : p.val ≠ i.val := fun e => h (Fin.ext e)
      have he' : p.val < i.val + 1 ↔ p.val < i.val := by omega
      simp only [he', ite_eq_right h, add_zero]
  unfold prefixContent appendContent
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : k = v i <;> simp [h, eq_comm]

/-- The total size of a prefix equals its length. -/
theorem sum_prefixContent (v : Fin b → Fin n) {a : ℕ} (ha : a ≤ b) :
    (∑ k, prefixContent v a k) = a := by
  induction a with
  | zero => simp [prefixContent_zero]
  | succ a ih =>
    have h := prefixContent_succ v ⟨a, ha⟩
    change prefixContent v (a+1) = appendContent (prefixContent v a) _ at h
    rw [h, sum_appendContent, ih (by omega)]

/-- Appending does not change any of the original letters. -/
theorem snocWord_castSucc (v : Fin b → Fin n) (i : Fin n) (a : Fin b) :
    snocWord v i a.castSucc = v a := Fin.snoc_castSucc _ _ _

/-- The last occurrence is the letter that was appended. -/
theorem snocWord_last (v : Fin b → Fin n) (i : Fin n) : snocWord v i (Fin.last b) = i :=
  Fin.snoc_last _ _

/-- All prefixes not including the new letter have unchanged content. -/
theorem prefixContent_snoc (v : Fin b → Fin n) (i : Fin n) {a : ℕ} (ha : a ≤ b) :
    prefixContent (snocWord v i) a = prefixContent v a := by
  ext k
  unfold prefixContent
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, snocWord_castSucc, Fin.val_last, not_lt.mpr ha, false_and,
    ite_false, add_zero]

/-- Content after the last occurrence. -/
theorem wordContent_snoc (v : Fin b → Fin n) (i : Fin n) :
    wordContent (snocWord v i) = appendContent (wordContent v) i := by
  have h := prefixContent_succ (snocWord v i) (Fin.last b)
  rw [Fin.val_last, prefixContent_snoc v i le_rfl, snocWord_last] at h
  exact h

/-- At a fixed prefix, the increment tells us the newly read letter. -/
theorem appendContent_injective (γ : Fin n → ℕ) :
    Function.Injective (appendContent γ) := by
  intro i j he
  by_contra h
  have := congrFun he i
  simp [appendContent, h] at this

/-- The nonempty prefix contents together determine every letter. -/
theorem word_eq_of_prefixes {v w : Fin b → Fin n}
    (he : ∀ i : Fin b, prefixContent v (i.val+1) = prefixContent w (i.val+1)) : v = w := by
  funext i
  have hpre : prefixContent v i.val = prefixContent w i.val := by
    by_cases hi : i.val = 0
    · rw [hi, prefixContent_zero, prefixContent_zero]
    · let j : Fin b := ⟨i.val-1, by omega⟩
      have hj : j.val + 1 = i.val := Nat.sub_add_cancel (by omega)
      simpa only [hj] using he j
  have h := he i
  rw [prefixContent_succ, prefixContent_succ, hpre] at h
  exact appendContent_injective _ h

end LeanSF.QtKostka
