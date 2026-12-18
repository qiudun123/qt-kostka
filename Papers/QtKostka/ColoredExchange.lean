module

public import Papers.QtKostka.PlacementCancellation

/-!
# Step 3 on colored pairs

A single exchange produces a list. The separate first term and the
two choices for each integer in the half-open range are kept even when
two entries of the list are the same.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ}

/-- The exact half-open integer interval in the second branch of Step 3. -/
def exchangeInterval (i : Fin (n-1)) (e : Fin n → ℕ) : Finset ℕ :=
  Finset.Ioc (min (e (smallLetter i)) (e (largeLetter i)))
    (max (e (smallLetter i)) (e (largeLetter i)))

/-- Replace the two adjacent exponents by j and the complementary exponent. -/
def exchangeExponent (i : Fin (n-1)) (e : Fin n → ℕ) (j : ℕ) (a : Fin n) : ℕ :=
  if a = smallLetter i then j else
  if a = largeLetter i then e (smallLetter i) + e (largeLetter i) - j else e a

/-- The replacement has exactly the displayed coordinates. -/
theorem exchangeExponent_spec (i : Fin (n-1)) (e : Fin n → ℕ) (j : ℕ) :
    exchangeExponent i e j (smallLetter i) = j ∧
    exchangeExponent i e j (largeLetter i) = e (smallLetter i) + e (largeLetter i) - j ∧
    ∀ a, a ≠ smallLetter i → a ≠ largeLetter i → exchangeExponent i e j a = e a := by
  simp only [exchangeExponent, ite_true, (smallLetter_lt i).ne', ite_false, true_and]
  exact fun _ ha hb => by rw [ite_eq_right ha, ite_eq_right hb]

/-- No truncation occurs in the complementary exponent for any allowed choice. -/
theorem exchangeExponent_sum (i : Fin (n-1)) (e : Fin n → ℕ) {j : ℕ}
    (hj : j ∈ exchangeInterval i e) :
    exchangeExponent i e j (smallLetter i) + exchangeExponent i e j (largeLetter i) =
      e (smallLetter i) + e (largeLetter i) := by
  rw [(exchangeExponent_spec i e j).1, (exchangeExponent_spec i e j).2.1]
  have h := (Finset.mem_Ioc.mp hj).2
  omega

/-- Both color choices of the second branch for one allowed integer. -/
def exchangeChoices (i : Fin (n-1)) (p : ColoredTerm n) (j : ℕ) : List (ColoredTerm n) :=
  [(exchangeExponent i p.1 j, p.2), (exchangeExponent i p.1 j, nextColor p.2)]

/-- The complete list of replacements of a single colored pair. -/
noncomputable def exchangeOutputs (i : Fin (n-1)) (p : ColoredTerm n) : List (ColoredTerm n) :=
  (p.1 ∘ positionSwap i, nextColor p.2) ::
    (exchangeInterval i p.1).toList.flatMap (exchangeChoices i p)

/-- There are two terms per integer, in addition to the always present transposed term. -/
theorem exchangeOutputs_length (i : Fin (n-1)) (p : ColoredTerm n) :
    (exchangeOutputs i p).length = 2 * (exchangeInterval i p.1).card + 1 := by
  have h (l : List ℕ) : (l.flatMap (exchangeChoices i p)).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      change 2 + _ = _
      omega
  rw [exchangeOutputs, List.length_cons, h, Finset.length_toList]

/-- For an ascending pair the extreme choice reproduces the transposed sequence. -/
theorem exchangeExponent_swap (i : Fin (n-1)) (e : Fin n → ℕ) :
    exchangeExponent i e (e (largeLetter i)) = e ∘ positionSwap i := by
  funext a
  rw [Function.comp_apply, positionSwap, Equiv.swap_apply_def, exchangeExponent]
  split_ifs with ha hb
  · rfl
  · rw [Nat.add_sub_cancel]
  · rfl

/-- The extra copy occurs in the tail, independently of the first term. -/
theorem exchangeOutputs_duplicate (i : Fin (n-1)) (p : ColoredTerm n)
    (h : p.1 (smallLetter i) < p.1 (largeLetter i)) :
    (p.1 ∘ positionSwap i, nextColor p.2) ∈ (exchangeOutputs i p).tail := by
  rw [exchangeOutputs, List.tail_cons, List.mem_flatMap]
  refine ⟨p.1 (largeLetter i), Finset.mem_toList.mpr ?_, ?_⟩
  · rw [exchangeInterval, min_eq_left h.le, max_eq_right h.le, Finset.mem_Ioc]
    exact ⟨h, le_rfl⟩
  · rw [exchangeChoices, exchangeExponent_swap]
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

end LeanSF.QtKostka
