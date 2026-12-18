module

public import Papers.QtKostka.SurvivingWords

/-!
# A sign change for an equal attacking pair

Choose the last possible second position of a conflict and then its
last possible partner. No comparison involving a still later equal
letter at that partner can occur. This choice uses only the unsigned
word and does not require an ordering of the signs.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField SignedAlphabet
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ ρ : Nat.Partition n} {k : ℕ} {w : Fin n → Fin k} {u v x : Fin n}

/-- Attacks form an interval up to the next occurrence of a column. -/
theorem attack_inside (huv : Attacks μ u v) (hux : u < x) (hxv : x < v) : Attacks μ x v := by
  rw [attacks_iff] at huv ⊢
  refine ⟨hxv, ?_⟩
  by_cases hx : x ∈ descentDomain μ
  · have hu : u ∈ descentDomain μ := by
      rw [mem_descentDomain] at hx ⊢
      have := (index_lt_iff μ _ _).mp hux
      omega
    have hl := lower_strict hu hx hux
    rw [cutoff, ite_eq_left hu] at huv
    rw [cutoff, ite_eq_left hx]
    exact huv.2.trans hl
  · rw [cutoff, ite_eq_right hx]
    exact v.isLt

/-- If an attacking pair starts above the bottom row, its endpoint attacks the lower box. -/
theorem attack_below (huv : Attacks μ u v) (hu : u ∈ descentDomain μ) :
    Attacks μ v (lower μ u) := by
  obtain ⟨hr,hc⟩ := lower_spec hu
  unfold Attacks RightOf at huv ⊢
  omega

/-- The position to flip has one following equal attack and no equal entry immediately below. -/
def IsQChoice (μ : Nat.Partition n) (w : Fin n → Fin k) (u v : Fin n) : Prop :=
  Attacks μ u v ∧ w u = w v ∧ (∀ j, Attacks μ u j → w u = w j → j = v) ∧
    (u ∈ descentDomain μ → w u ≠ w (lower μ u))

/-- Any conflict supplies a sign change with the required properties. -/
theorem exists_qChoice (he : ∃ i j, Attacks μ i j ∧ w i = w j) :
    ∃ u v, IsQChoice μ w u v := by
  let V := Finset.univ.filter fun j => ∃ i, Attacks μ i j ∧ w i = w j
  have hv : V.Nonempty := by
    obtain ⟨i,j,h⟩ := he
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,h⟩⟩
  let v := V.max' hv
  let U := Finset.univ.filter fun i => Attacks μ i v ∧ w i = w v
  have hu : U.Nonempty := by
    obtain ⟨i,h⟩ := (Finset.mem_filter.mp (V.max'_mem hv)).2
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  let u := U.max' hu
  obtain ⟨ha,hw⟩ : Attacks μ u v ∧ w u = w v := (Finset.mem_filter.mp (U.max'_mem hu)).2
  refine ⟨u,v,ha,hw,?_,?_⟩
  · intro j hj heq
    have hjv : j ≤ v := Finset.le_max' V j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hj,heq⟩)
    refine hjv.eq_or_lt.resolve_right fun hlt => ?_
    have huj := ((attacks_iff _ _ _).mp hj).1
    exact huj.not_ge (Finset.le_max' U j (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,attack_inside ha huj hlt,heq.symm.trans hw⟩))
  · intro hd hl
    have hb := attack_below ha hd
    exact ((attacks_iff _ _ _).mp hb).1.not_ge (Finset.le_max' V _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,v,hb,hw.symm.trans hl⟩))

end LeanSF.QtKostka
