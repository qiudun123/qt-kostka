module

public import Papers.QtKostka.FirstWordOrder
public import Papers.QtKostka.WordLinear

/-!
# The first triangular word basis

This is the initial construction in Lemma A.4, before any interchanges.
The extension holds over any field with a nonzero scaling parameter.
The statement at the end is for the specified color field and the width
of the given diagram.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n b L : ℕ} {y : Fin n → ℤ} {K D : Type*} [Field K] [LinearOrder D] {t : K}

/-- For a nonzero parameter the degree appearing in the normalization is
the actual polynomial degree of the diagonal product. -/
theorem wordTriangular_iff_degree (ht : t ≠ 0) (k : (Fin b → Fin n) → D)
    (F : (Fin b → Fin n) → WordFn n b K) :
    WordTriangular L y t k F ↔
      (∀ u, WordHomogeneous t (wordDelta L y t u).totalDegree (F u)) ∧
        (∀ u, F u u = wordDelta L y t u) ∧ (∀ u v, k v < k u → F u v = 0) := by
  simp only [WordTriangular, wordDelta_degree ht]

/-- The three specified properties imply independence for every injective ordering key. -/
theorem WordTriangular.independent {k : (Fin b → Fin n) → D}
    {F : (Fin b → Fin n) → WordFn n b K} (h : WordTriangular L y t k F)
    (hk : Function.Injective k) (ht : t ≠ 0) :
    LinearIndependent (MvPolynomial (Fin n) K) F :=
  triangular_independent hk h.2.2 fun u => by rw [h.2.1 u]; exact wordDelta_ne_zero ht _ _ _

/-- All four assertions for the family obtained by appending one letter. -/
theorem firstExtension_basis (hn : 0 < n) (hL : 0 < L) (ht : t ≠ 0)
    {F : (Fin b → Fin n) → WordFn n b K} (hb : IsWordBasis t F)
    (hf : WordTriangular L y t (wordOrderKey L y) F) :
    IsWordBasis t (firstExtension L y t F) ∧
      WordTriangular L y t (firstWordKey L y) (firstExtension L y t F) := by
  have h : WordTriangular L y t (firstWordKey L y) (firstExtension L y t F) :=
    ⟨firstExtension_homogeneous hf.1, firstExtension_diagonal hf.2.1,
      firstExtension_vanish hL fun u v h => hf.2.2 u v ((wordBefore_iff_key_lt hL).mp h)⟩
  exact ⟨⟨h.independent (firstWordKey_injective hL y b) ht, firstExtension_span hn L y hb.2⟩, h⟩

/-- Lemma A.4. The new length is b+1, so its allowed range is exactly 1 through n.
The prefix family is arbitrary subject to the hypotheses of the lemma. -/
def FirstBasis : Prop :=
  ∀ {n b : ℕ} (μ : Nat.Partition n) (y : Fin n → ℤ), b + 1 ≤ n →
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    ∀ F : (Fin b → Fin n) → WordFn n b (ColorField n),
      IsWordBasis (tau n) F →
      WordTriangular (width μ) y (tau n) (wordOrderKey (width μ) y) F →
      let G := firstExtension (width μ) y (tau n) F
      IsWordBasis (tau n) G ∧ WordTriangular (width μ) y (tau n) (firstWordKey (width μ) y) G

/-- The initial extension is a normalized homogeneous basis over the polynomial ring. -/
theorem firstBasis : FirstBasis := by
  intro n b μ y hb
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  intro _ F hF h
  have hn : 0 < n := by omega
  have ht : tau n ≠ 0 := (tau_isPrimitiveRoot n).ne_zero (Nat.ne_zero_of_lt (twice_lt_colorModulus n))
  exact firstExtension_basis hn (width_pos μ hn) ht hF h

end LeanSF.QtKostka
