module

public import Papers.QtKostka.WordCorrection

/-!
# The neighboring interchange

Only the earlier function is changed. Its new value at the following word
is zero, its own diagonal is unchanged, and adding back the same multiple
recovers the original family over the coefficient ring.
-/

@[expose] public section

namespace LeanSF.QtKostka

section Elementary

variable {W R A : Type*} [DecidableEq W] [CommRing R] [AddCommGroup A] [Module R A]

/-- Subtract c times the w member from the v member and leave all others fixed. -/
def correctFamily (G : W → A) (v w : W) (c : R) (u : W) : A :=
  if u = v then G v - c • G w else G u

/-- The only changed member. -/
theorem correctFamily_self (G : W → A) (v w : W) (c : R) :
    correctFamily G v w c v = G v - c • G w := by simp [correctFamily]

/-- All other members are unchanged. -/
theorem correctFamily_other (G : W → A) {u v : W} (w : W) (c : R) (hu : u ≠ v) :
    correctFamily G v w c u = G u := by simp [correctFamily, hu]

/-- The elementary operation is inverted by adding back the same multiple. -/
theorem correctFamily_inverse (G : W → A) {v w : W} (c : R) (h : v ≠ w) :
    correctFamily (correctFamily G v w c) v w (-c) = G := by
  funext u
  by_cases hu : u = v
  · subst u
    rw [correctFamily_self, correctFamily_self, correctFamily_other G w c h.symm,
      neg_smul, sub_neg_eq_add, sub_add_cancel]
  · rw [correctFamily_other _ _ _ hu, correctFamily_other _ _ _ hu]

/-- A correction cannot enlarge the span. -/
theorem correctFamily_span_le (G : W → A) (v w : W) (c : R) :
    Submodule.span R (Set.range (correctFamily G v w c)) ≤ Submodule.span R (Set.range G) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u, rfl⟩
  have hg (x) : G x ∈ Submodule.span R (Set.range G) :=
    Submodule.subset_span (Set.mem_range_self x)
  by_cases hu : u = v
  · subst u
    rw [correctFamily_self]
    exact sub_mem (hg v) (Submodule.smul_mem _ _ (hg w))
  · rw [correctFamily_other _ _ _ hu]
    exact hg u

/-- The two families span the same module. -/
theorem correctFamily_span (G : W → A) {v w : W} (c : R) (h : v ≠ w) :
    Submodule.span R (Set.range (correctFamily G v w c)) = Submodule.span R (Set.range G) := by
  apply le_antisymm (correctFamily_span_le _ _ _ _)
  have he := correctFamily_span_le (correctFamily G v w c) v w (-c)
  rwa [correctFamily_inverse G c h] at he

end Elementary

variable {n b L : ℕ} {y : Fin n → ℤ} {K D : Type*} [Field K] [LinearOrder D]
  {t : K} {k : (Fin b → Fin n) → D} {v w : Fin b → Fin n}
  {G : (Fin b → Fin n) → WordFn n b K}

/-- With the correction coefficient, all three triangular conditions survive the swap. -/
theorem correctFamily_triangular (hk : Function.Injective k) (ht : t ≠ 0)
    (hg : WordTriangular L y t k G) (h : KeyNeighbors k v w)
    {c : MvPolynomial (Fin n) K} (hc : G v w = c * G w w) :
    WordTriangular L y t (swapKey k v w) (correctFamily G v w c) := by
  refine ⟨fun u => ?_, fun u => ?_, fun u z hz => ?_⟩
  · by_cases hu : u = v
    · subst u
      rw [correctFamily_self]
      exact neighbor_homogeneous ht hg hc
    · rw [correctFamily_other _ _ _ hu]
      exact hg.1 u
  · by_cases hu : u = v
    · subst u
      rw [correctFamily_self, Pi.sub_apply, Pi.smul_apply, hg.2.2 w v h.1, smul_zero,
        sub_zero, hg.2.1]
    · rw [correctFamily_other _ _ _ hu, hg.2.1]
  · rcases (h.swap_iff hk z u).mp hz with ⟨rfl, rfl⟩ | ⟨hz', _⟩
    · rw [correctFamily_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc, sub_self]
    · by_cases hu : u = v
      · subst u
        rw [correctFamily_self, Pi.sub_apply, Pi.smul_apply, hg.2.2 v z hz',
          hg.2.2 w z (hz'.trans h.1), smul_zero, sub_zero]
      · rw [correctFamily_other _ _ _ hu, hg.2.2 u z hz']

/-- A neighboring pair with relatively prime separating differences can be interchanged. -/
theorem interchange_of_coprime (hk : Function.Injective k) (ht : t ≠ 0)
    (hb : IsWordBasis t G) (hg : WordTriangular L y t k G)
    (h : KeyNeighbors k v w) (hs : CoprimeDifferences t v w) :
    ∃ c : MvPolynomial (Fin n) K, IsWordBasis t (correctFamily G v w c) ∧
      WordTriangular L y t (swapKey k v w) (correctFamily G v w c) := by
  obtain ⟨c, hc⟩ := neighbor_coefficient hk ht hb hg h hs
  have hg' := correctFamily_triangular hk ht hg h hc
  exact ⟨c, ⟨hg'.independent (swapKey_injective hk v w) ht,
    (correctFamily_span G c h.ne).trans hb.2⟩, hg'⟩

/-- Lemma A.5 on the given color field. Any injective key in a linear order
can be used to list the words, including their positions in an explicit list. -/
def Interchange : Prop :=
  ∀ {n b : ℕ} (μ : Nat.Partition n) (y : Fin n → ℤ) {D : Type*} [LinearOrder D]
    (k : (Fin b → Fin n) → D), Function.Injective k →
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    ∀ (G : (Fin b → Fin n) → WordFn n b (ColorField n)) (v w : Fin b → Fin n),
      IsWordBasis (tau n) G → WordTriangular (width μ) y (tau n) k G →
      KeyNeighbors k v w → CoprimeDifferences (tau n) v w →
      ∃ c : MvPolynomial (Fin n) (ColorField n), IsWordBasis (tau n) (correctFamily G v w c) ∧
        WordTriangular (width μ) y (tau n) (swapKey k v w) (correctFamily G v w c)

/-- Interchange at every length, in particular throughout 0 ≤ b ≤ n. -/
theorem interchange : Interchange := by
  intro n b μ y D _ k hk
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  intro _ G v w hb hg h hs
  have ht : tau n ≠ 0 := (tau_isPrimitiveRoot n).ne_zero (Nat.ne_zero_of_lt (twice_lt_colorModulus n))
  exact interchange_of_coprime hk ht hb hg h hs

end LeanSF.QtKostka
