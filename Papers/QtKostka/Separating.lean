module

public import Papers.QtKostka.WordSpecialization

/-!
# The separating polynomial for each standard filling

A single joint representative for the interpolant at v(T) supplies the
polynomial for all earlier fillings simultaneously. Only the coefficients
are specialized. The x variables are retained in the polynomial ring.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial

/-- Proposition A.1. Degree, nonzero diagonal, and vanishing on every earlier
standard filling are required of the same polynomial. -/
def Separating : Prop :=
  ∀ {n : ℕ} (μ : Nat.Partition n) (T : StandardWord n),
    ∃ p : MvPolynomial (Fin n) (ColorField n), p.totalDegree ≤ fillingDegree μ T ∧
      eval (coordinates μ T) p ≠ 0 ∧
      ∀ S : StandardWord n, fillingKey μ S < fillingKey μ T → eval (coordinates μ S) p = 0

/-- Specialization of the word interpolant proves separation in the full filling order. -/
theorem separating : Separating := by
  intro n μ T
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let y := segmentOffsets μ (descents μ T)
  let v := fillingWord μ T
  obtain ⟨F, _, hh, hd, hz⟩ := wordInterpolation μ y (le_refl n)
  obtain ⟨p, hp, he⟩ := hh v
  refine ⟨specializeWord (readingValues μ) p, ?_, ?_, ?_⟩
  · exact (specializeWord_homogeneous _ hp).trans_eq (fillingWord_degree μ T)
  · rw [specializeWord_eval μ p v T (fillingWord_specialization μ T), he, hd]
    exact fillingWord_delta_ne_zero μ T
  · intro S hs
    obtain ⟨w, hw, hcoord⟩ := earlierWords μ T S hs
    have hn : 0 < n := Nat.zero_lt_of_lt hw.choose.isLt
    have hlt : wordOrderKey (width μ) y w < wordOrderKey (width μ) y v :=
      (wordBefore_iff_key_lt (width_pos μ hn)).mp hw
    rw [specializeWord_eval μ p w S hcoord, he, hz v w hlt, map_zero]

end LeanSF.QtKostka
