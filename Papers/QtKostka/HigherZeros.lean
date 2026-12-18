module

public import Papers.QtKostka.PacketInvariant

/-!
# Testing higher flags on a single refinement

Every permutation coarsens to a word of the specified content.
The word has weak descents containing all strict descents of the
permutation. Its refinements all give the same invariant value.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ} {L : List (OrbitTerm n)} {s : ℕ} {D : Finset (Fin n)}

/-- One listed permutation of the word suffices for a vanishing certificate. -/
def ZeroRefinement (α : Fin k → ℕ) (B : Fin n → ℕ) (L : List (OrbitTerm n))
    (y : Fin n → Fin k) (g : Fin n → Fin n) : Prop :=
  (∀ i j, g i = g j → i = j) ∧ (∀ i, g i ∈ labelBlock n α (y i)) ∧
    bitReduce n 12 (orbitMasks B g L) = 0

/-- Every higher weak word has a refinement where the upper polynomial vanishes. -/
def HigherZeros (μ : Nat.Partition n) (D : Finset (Fin n)) (α : Fin k → ℕ)
    (B : Fin n → ℕ) (L : List (OrbitTerm n)) : Prop :=
  ∀ u : ContentWords n α, descentKey D < descentKey (weakDescents μ u.val) →
    ∃ g, ZeroRefinement α B L u.val g

/-- From one refinement on each relevant word to every higher standard row. -/
theorem HigherZeros.vanish {B : Fin n → ℕ} (h : HigherZeros μ D α B L)
    (hB : ∀ j, boxLabel (reading μ j) = B j)
    (ha : IsWeakComposition n α) (hg : Packet α s L) (T : StandardWord n)
    (ht : descentKey D < descentKey (descents μ T)) :
    orbitList μ L T = 0 := by
  let u : ContentWords n α := ⟨underlyingWord ha T, underlyingWord_content ha T⟩
  have hr : IsRefinement α u.val T := underlyingWord_refines ha T
  obtain ⟨g,hi,hg',hz⟩ := h u (ht.trans_le (descentKey_mono (refinement_descents μ hr).2))
  let U : StandardWord n :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨fun _ _ => hi _ _,rfl⟩)
  have hu : IsRefinement α u.val U := refinement_iff_mem.mpr hg'
  have hv := (blockFixed_iff_refinements μ ha false _).mp
    (mem_blockInvariants.mp (hg.invariant μ)).2 u.val u.property
  rw [hv T hr,← hv U hu,← orbitMasks_value B hB U,← bitReduce_value n 12]
  change bitValue n (bitReduce n 12 (orbitMasks B g L)) = 0
  rw [hz,bitValue_zero]

end LeanSF.QtKostka
