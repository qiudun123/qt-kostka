module

public import Papers.QtKostka.ExchangeInterval

/-!
# Isolating the two adjacent variables of a colored monomial

The factors outside the adjacent pair remain fixed for every term. The
same evaluation can be obtained by switching the two letters of a filling
or by transposing the two exponents.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ}

/-- Product of all powers except the two affected by the exchange. -/
noncomputable def outsidePowers (μ : Nat.Partition n) (i : Fin (n-1))
    (e : Fin n → ℕ) (T : StandardWord n) : ColorField n :=
  ∏ j ∈ (Finset.univ.erase (smallLetter i)).erase (largeLetter i), coordinates μ T j ^ e j

/-- The outside product depends only on the unaffected exponents. -/
theorem outsidePowers_congr (μ : Nat.Partition n) (i : Fin (n-1))
    {e f : Fin n → ℕ} (T : StandardWord n)
    (h : ∀ a, a ≠ smallLetter i → a ≠ largeLetter i → f a = e a) :
    outsidePowers μ i f T = outsidePowers μ i e T := by
  apply Finset.prod_congr rfl
  intro a ha
  obtain ⟨hb, he⟩ := Finset.mem_erase.mp ha
  rw [h a (Finset.mem_erase.mp he).1 hb]

/-- Extract both individual powers and the common outside factor. -/
theorem coloredMonomial_split (μ : Nat.Partition n) (i : Fin (n-1)) (e : Fin n → ℕ)
    (z : Color n) (T : StandardWord n) :
    coloredMonomial μ e z T =
      (colorPower z * outsidePowers μ i e T) *
        (coordinates μ T (smallLetter i) ^ e (smallLetter i) *
          coordinates μ T (largeLetter i) ^ e (largeLetter i)) := by
  let f := fun j => coordinates μ T j ^ e j
  have hj : largeLetter i ∈ Finset.univ.erase (smallLetter i) :=
    Finset.mem_erase.mpr ⟨(smallLetter_lt i).ne', Finset.mem_univ _⟩
  rw [coloredMonomial, outsidePowers,
    ← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ (smallLetter i)),
    ← Finset.mul_prod_erase _ f hj]
  dsimp only [f]
  ring

/-- The second kind of replacement modifies just the displayed two powers. -/
theorem coloredMonomial_replace (μ : Nat.Partition n) (i : Fin (n-1)) (e : Fin n → ℕ)
    (z : Color n) (T : StandardWord n) (j : ℕ) :
    coloredMonomial μ (exchangeExponent i e j) z T =
      (colorPower z * outsidePowers μ i e T) *
        (coordinates μ T (smallLetter i) ^ j *
          coordinates μ T (largeLetter i) ^ (e (smallLetter i) + e (largeLetter i) - j)) := by
  obtain ⟨hs, hl, ho⟩ := exchangeExponent_spec i e j
  rw [coloredMonomial_split μ i, outsidePowers_congr μ i T ho, hs, hl]

/-- The first kind of replacement simply exchanges the two powers. -/
theorem coloredMonomial_transpose (μ : Nat.Partition n) (i : Fin (n-1)) (e : Fin n → ℕ)
    (z : Color n) (T : StandardWord n) :
    coloredMonomial μ (e ∘ positionSwap i) z T =
      (colorPower z * outsidePowers μ i e T) *
        (coordinates μ T (smallLetter i) ^ e (largeLetter i) *
          coordinates μ T (largeLetter i) ^ e (smallLetter i)) := by
  rw [← exchangeExponent_swap, coloredMonomial_replace, Nat.add_sub_cancel]

/-- Interchanging the letters of a filling gives the monomial with transposed exponents. -/
theorem coloredMonomial_switch (μ : Nat.Partition n) (i : Fin (n-1)) (e : Fin n → ℕ)
    (z : Color n) (T : StandardWord n) :
    coloredMonomial μ e z (switchLetters (smallLetter i) (largeLetter i) T) =
      coloredMonomial μ (e ∘ positionSwap i) z T := by
  rw [coloredMonomial, coloredMonomial]
  apply congrArg (colorPower z * ·)
  apply Fintype.prod_equiv (positionSwap i)
  intro a
  rw [coordinates_switch, Function.comp_apply, positionSwap, Equiv.swap_apply_self]

end LeanSF.QtKostka
