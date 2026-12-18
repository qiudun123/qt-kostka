module

public import Papers.QtKostka.SurvivingWords

/-!
# A distinguished sign for a row violation

Choose a minimum violating letter, breaking ties by earliest reading
position. Entries before it must be strictly larger. All letters in
its row and the row just below are at least as large.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField SignedAlphabet
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ ρ : Nat.Partition n} {k : ℕ} {w : Fin n → Fin k} {u v x : Fin n}

/-- Local inequalities needed for the second sign change. -/
def IsTChoice (μ : Nat.Partition n) (w : Fin n → Fin k) (u : Fin n) : Prop :=
  (w u).val < rowAt μ u ∧ (∀ j, j < u → w u < w j) ∧
    ∀ j, rowAt μ u ≤ rowAt μ j + 1 → w u ≤ w j

/-- Choose the minimum pair of letter and position among violations. -/
theorem exists_tChoice (he : ∃ j, (w j).val < rowAt μ j) : ∃ u, IsTChoice μ w u := by
  let S := Finset.univ.filter fun j => (w j).val < rowAt μ j
  have hs : S.Nonempty := by
    obtain ⟨j,hj⟩ := he
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  obtain ⟨u,hu,hm⟩ := Finset.exists_min_image S (fun j => toLex (w j,j)) hs
  have hb := (Finset.mem_filter.mp hu).2
  refine ⟨u,hb,?_,?_⟩
  · intro j hj
    by_contra! hn
    have hr := (index_lt_iff μ _ _).mp hj
    have hv : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    have hl : toLex (w j,j) < toLex (w u,u) :=
      Prod.Lex.toLex_lt_toLex.mpr (hn.lt_or_eq.imp_right fun h => ⟨h,hj⟩)
    exact hl.not_ge (hm j hv)
  · intro j hj
    by_contra! hn
    have hv : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    exact (Prod.Lex.toLex_lt_toLex.mpr (.inl hn) :
      toLex (w j,j) < toLex (w u,u)).not_ge (hm j hv)

/-- The selected position is above the bottom row. -/
theorem IsTChoice.domain (h : IsTChoice μ w u) : u ∈ descentDomain μ :=
  mem_descentDomain.mpr (lt_of_le_of_lt (Nat.zero_le _) h.1)

/-- A later attacked letter is at least as large as the selected value. -/
theorem IsTChoice.attack_le (h : IsTChoice μ w u) (ha : Attacks μ u v) : w u ≤ w v := by
  apply h.2.2
  unfold Attacks RightOf at ha
  omega

/-- The letter directly below the selected one is at least as large. -/
theorem IsTChoice.lower_le (h : IsTChoice μ w u) : w u ≤ w (lower μ u) :=
  h.2.2 _ (lower_spec h.domain).1.ge

end LeanSF.QtKostka
