module

public import Papers.QtKostka.WordDifferences
public import Papers.QtKostka.WordSort

/-!
# Interpolation in the final order

Start with the unique empty word. At each new length, the first extension
is reordered by consecutive inversions. The two separating functions at
each step depend only on the original order and the final order.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n b L : ℕ} {K D E : Type*} [Field K] [LinearOrder D] [LinearOrder E]

/-- A family of normalized homogeneous interpolants forming an R-basis. -/
def HasWordBasis (L : ℕ) (y : Fin n → ℤ) (t : K) (k : (Fin b → Fin n) → D) : Prop :=
  ∃ F, IsWordBasis t F ∧ WordTriangular L y t k F

/-- The empty word has the constant interpolant one, even for an empty alphabet. -/
theorem empty_word_basis (L : ℕ) (y : Fin n → ℤ) (t : K) :
    HasWordBasis L y t (wordOrderKey (b := 0) L y) := by
  let u : Fin 0 → Fin n := Fin.elim0
  let F : (Fin 0 → Fin n) → WordFn n 0 K := fun _ => 1
  have hh (v) : WordHomogeneous t (wordDegree L y v) (F v) := by
    rw [wordHomogeneous_iff]
    refine ⟨(wordAlgebra n 0 t).one_mem, fun z => ?_⟩
    have he : wordDegree L y v = 0 := by simp [wordDegree]
    rw [he]
    exact MvPolynomial.isHomogeneous_one _ _
  have hg : WordTriangular L y t (wordOrderKey L y) F := by
    refine ⟨hh, fun v => ?_, fun v z h => ?_⟩
    · simp [F, wordDelta]
    · exact (h.ne (congrArg _ (Subsingleton.elim z v))).elim
  refine ⟨F, ⟨?_, ?_⟩, hg⟩
  · exact triangular_independent (fun _ _ _ => Subsingleton.elim _ _) hg.2.2
      (fun _ => one_ne_zero)
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨v, rfl⟩
      exact (wordAlgebra n 0 t).one_mem
    · intro f _
      have he : f = f u • F u := by
        funext v
        have hv : v = u := Subsingleton.elim _ _
        subst v
        simp [F]
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self u))

/-- Reorder a normalized basis whenever each reversed pair admits the two tests. -/
theorem reorder_word_basis (L : ℕ) (y : Fin n → ℤ) {t : K} (ht : t ≠ 0)
    {k : (Fin b → Fin n) → D} {j : (Fin b → Fin n) → E}
    (hk : Function.Injective k) (hj : Function.Injective j)
    (h : HasWordBasis L y t k)
    (hr : ∀ v w, k v < k w → j w < j v → CoprimeDifferences t v w) :
    HasWordBasis L y t j := by
  have step : ∀ (q : (Fin b → Fin n) → D) v w, Function.Injective q → KeyNeighbors q v w →
      k v < k w → j w < j v → HasWordBasis L y t q → HasWordBasis L y t (swapKey q v w) := by
    intro q v w hq hn h0 h1 hg
    obtain ⟨G, hb, hG⟩ := hg
    obtain ⟨c, hc⟩ := interchange_of_coprime hq ht hb hG hn (hr v w h0 h1)
    exact ⟨_, hc⟩
  obtain ⟨q, ⟨G, hb, hg⟩, he⟩ := sort_by_neighbors k j hk hj (HasWordBasis L y t) h step
  exact ⟨G, hb, hg.1, hg.2.1, fun u v hv => hg.2.2 u v ((he v u).mpr hv)⟩

/-- Lemma A.6, with all lengths including zero, and arbitrary integral key offsets. -/
def WordInterpolation : Prop :=
  ∀ {n b : ℕ} (μ : Nat.Partition n) (y : Fin n → ℤ), b ≤ n →
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    HasWordBasis (width μ) y (tau n) (wordOrderKey (b := b) (width μ) y)

/-- The word interpolation theorem in the final, longest-different-prefix order. -/
theorem wordInterpolation : WordInterpolation := by
  intro n b μ y hb
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have ht : tau n ≠ 0 := (tau_isPrimitiveRoot n).ne_zero (Nat.ne_zero_of_lt (twice_lt_colorModulus n))
  induction b with
  | zero => exact empty_word_basis (width μ) y (tau n)
  | succ b ih =>
    have hn : 0 < n := by omega
    have hL := width_pos μ hn
    obtain ⟨F, hbF, hF⟩ := ih (by omega)
    refine reorder_word_basis _ _ ht (firstWordKey_injective hL y b)
      (wordOrderKey_injective hL y (b+1)) ⟨_, firstBasis μ y hb F hbF hF⟩ ?_
    exact fun _ _ ho hr => reversed_coprime μ y hb ho hr

end LeanSF.QtKostka
