module

public import Papers.QtKostka.AttackMatching

/-!
# Middle positions of selected vertical pairs

A free middle box receives an attack from a selected high endpoint
if and only if it attacks a selected low endpoint. The two letters
at these endpoints are fixed.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {μ : Nat.Partition n} {i : Fin (k-1)} {p : Fin n} {w v : Fin n → Fin k} {P : Finset (Fin n × Fin n)} {V F : Finset (Fin n)} {a b j : Fin n}

/-- Every pair in P connects a box to its lower neighbor. -/
def VerticalPairs (μ : Nat.Partition n) (P : Finset (Fin n × Fin n)) : Prop :=
  ∀ e ∈ P, e.1 ∈ descentDomain μ ∧ lower μ e.1 = e.2

/-- Selected descents indeed have this geometry. -/
theorem verticalPairs_chosen {D : Finset (Fin n)} (hD : D ⊆ descents μ w)
    (V : Finset (Fin n)) : VerticalPairs μ (chosenVertical μ D V) := by
  intro e he
  obtain ⟨ha,_,_,hb⟩ := mem_chosenVertical.mp he
  exact ⟨(Finset.mem_filter.mp (hD ha)).1,hb⟩

/-- A free position between the two endpoints of a selected pair. -/
def IsMiddle (μ : Nat.Partition n) (P : Finset (Fin n × Fin n)) (j : Fin n) : Prop :=
  ∃ e ∈ P, Attacks μ e.1 j

/-- Equivalence of the incoming and outgoing tests. -/
theorem middle_iff (hp : VerticalPairs μ P) :
    IsMiddle μ P j ↔ ∃ e ∈ P, Attacks μ j e.2 := by
  apply exists_congr
  intro e
  apply and_congr_right
  intro he
  rw [attack_lower_iff (hp _ he).1,(hp _ he).2]

/-- A covered source of a strict inversion must be a selected top. -/
theorem LetterMatching.top (h : LetterMatching i w V P)
    (ha : a ∈ V) (hn : a ∉ unpaired V P) (he : w a = right i) :
    ∃ e ∈ P, e.1 = a := by
  have hx : a ∈ P.image Prod.fst ∪ P.image Prod.snd :=
    Classical.byContradiction fun hx => hn (Finset.mem_sdiff.mpr ⟨ha,hx⟩)
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.mem_image.mp hx
  · obtain ⟨e,he',rfl⟩ := Finset.mem_image.mp hx
    exact ((left_lt_right i).ne ((h.1 _ he').2.2.2.symm.trans he)).elim

/-- A covered target of a strict inversion must be a selected bottom. -/
theorem LetterMatching.bottom (h : LetterMatching i w V P)
    (ha : a ∈ V) (hn : a ∉ unpaired V P) (he : w a = left i) :
    ∃ e ∈ P, e.2 = a := by
  have hx : a ∈ P.image Prod.fst ∪ P.image Prod.snd :=
    Classical.byContradiction fun hx => hn (Finset.mem_sdiff.mpr ⟨ha,hx⟩)
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨e,he',rfl⟩ := Finset.mem_image.mp hx
    exact ((left_lt_right i).ne (he.symm.trans (h.1 _ he').2.2.1)).elim
  · exact Finset.mem_image.mp hx

end LeanSF.QtKostka
