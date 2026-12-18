module

public import Papers.QtKostka.NeighborOrder
public import Papers.QtKostka.WordDivision

/-!
# Correcting the value at the following word

Test the earlier basis element against two functions in the algebra.
Triangular divisibility at its neighbor, followed by cancellation of the
relatively prime differences, gives a correction over K[z].
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial

variable {n b L : ℕ} {y : Fin n → ℤ} {K D : Type*} [Field K] [LinearOrder D]
  {t : K} {k : (Fin b → Fin n) → D} {v w : Fin b → Fin n}
  {G : (Fin b → Fin n) → WordFn n b K}

/-- The two separating functions are actual polynomial functions of the word values. -/
def CoprimeDifferences (t : K) (v w : Fin b → Fin n) : Prop :=
  ∃ f g : WordFn n b K, f ∈ wordAlgebra n b t ∧ g ∈ wordAlgebra n b t ∧
    IsRelPrime (f w - f v) (g w - g v)

/-- For every function in the word algebra its difference times the earlier
basis value at w is divisible by the diagonal at w. -/
theorem neighbor_difference_dvd (hk : Function.Injective k) (ht : t ≠ 0)
    (hb : IsWordBasis t G) (hg : WordTriangular L y t k G)
    (h : KeyNeighbors k v w) {f : WordFn n b K} (hf : f ∈ wordAlgebra n b t) :
    G w w ∣ (f w - f v) * G v w := by
  let p : WordFn n b K := (f - fun _ => f v) * G v
  have hp : p ∈ Submodule.span (MvPolynomial (Fin n) K) (Set.range G) := by
    rw [hb.2]
    change p ∈ wordAlgebra n b t
    exact mul_mem (sub_mem hf (wordConst_mem _ _ _)) (wordHomogeneous_iff.mp (hg.1 v)).1
  have hz (u : Fin b → Fin n) (hu : k u < k w) : p u = 0 := by
    change (f u - f v) * G v u = 0
    rcases (h.2 u hu).eq_or_lt with he | hl
    · rw [hk he, sub_self, zero_mul]
    · rw [hg.2.2 v u hl, mul_zero]
  have hd (u) : G u u ≠ 0 := by rw [hg.2.1]; exact wordDelta_ne_zero ht _ _ _
  exact triangular_dvd hk hg.2.2 hd hp w hz

/-- The correction coefficient is a polynomial in the ground indeterminates. -/
theorem neighbor_coefficient (hk : Function.Injective k) (ht : t ≠ 0)
    (hb : IsWordBasis t G) (hg : WordTriangular L y t k G)
    (h : KeyNeighbors k v w) (hs : CoprimeDifferences t v w) :
    ∃ c, G v w = c * G w w := by
  obtain ⟨f, g, hf, hg', hp⟩ := hs
  have hd : G w w ≠ 0 := by rw [hg.2.1]; exact wordDelta_ne_zero ht _ _ _
  obtain ⟨c, hc⟩ := dvd_of_two_multiples hd hp (neighbor_difference_dvd hk ht hb hg h hf)
    (neighbor_difference_dvd hk ht hb hg h hg')
  exact ⟨c, hc.trans (mul_comm _ _)⟩

/-- The corrected earlier function again has a single jointly homogeneous representative. -/
theorem neighbor_homogeneous (ht : t ≠ 0) (hg : WordTriangular L y t k G)
    {c : MvPolynomial (Fin n) K} (hc : G v w = c * G w w) :
    WordHomogeneous t (wordDegree L y v) (G v - c • G w) := by
  obtain ⟨hv, hvh⟩ := wordHomogeneous_iff.mp (hg.1 v)
  obtain ⟨hw, hwh⟩ := wordHomogeneous_iff.mp (hg.1 w)
  have hd : G w w ≠ 0 := by rw [hg.2.1]; exact wordDelta_ne_zero ht _ _ _
  have hm : (c * G w w).IsHomogeneous (wordDegree L y v) := hc ▸ hvh w
  apply wordHomogeneous_iff.mpr
  refine ⟨sub_mem hv ((wordAlgebra n b t).toSubmodule.smul_mem c hw), fun z => ?_⟩
  exact (hvh z).sub (homogeneous_multiplier hd (hwh w) hm (hwh z))

end LeanSF.QtKostka
