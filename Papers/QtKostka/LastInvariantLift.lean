module

public import Papers.QtKostka.SortingAdjoint
public import Papers.QtKostka.BlockBounds

/-!
# Fixed vectors in the opposite filtration

A single lift in the polynomial invariants realizes both the desired
values and vanishing on larger descent sets. The proof uses the
opposite generators before and after restriction.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)} {α : Fin k → ℕ} {s : ℤ}

/-- The invariant subspace of G for the generators with hats. -/
noncomputable def invariantLast (μ : Nat.Partition n) (s : ℤ) (D : Finset (Fin n))
    (α : Fin k → ℕ) : Submodule (ColorField n) (DescentFiber μ D → ColorField n) :=
  blockInvariants α (tau n) (fiberOperator μ D true) (lastSpace μ s D)

/-- Invariance and the whole set of requirements on a single polynomial function. -/
theorem invariantLast_lift (hα : IsWeakComposition n α)
    {g : DescentFiber μ D → ColorField n} (hg : g ∈ invariantLast μ s D α) :
    ∃ G ∈ invariantPolynomials μ s α, FiberLift true G g := by
  obtain ⟨hp, hv⟩ := mem_blockInvariants.mp hg
  obtain ⟨G, hG, hz, he⟩ := mem_lastSpace.mp hp
  rw [← polynomialInvariants_eq μ hα true]
  exact invariant_fiberLift hv ⟨G, hG, hz, he⟩

/-- The opposite generators on a lift vanish above D and restrict to the fiber action. -/
theorem upper_restriction {G : StandardWord n → ColorField n}
    {g : DescentFiber μ D → ColorField n} (h : FiberLift true G g) (i : Fin (n-1)) :
    (∀ T : StandardWord n, descentKey D < descentKey (descents μ T) → fillingOperator μ true i G T = 0) ∧
    ∀ T : DescentFiber μ D, fillingOperator μ true i G T.val = fiberOperator μ D true i g T :=
  h.exchange i

/-- Conversely the restriction of an invariant lift belongs to the fixed part of G. -/
theorem FiberLift.invariantLast_of_fixed {G : StandardWord n → ColorField n}
    {g : DescentFiber μ D → ColorField n} (h : FiberLift true G g)
    (hα : IsWeakComposition n α) (hG : G ∈ invariantPolynomials μ s α) :
    g ∈ invariantLast μ s D α := by
  rw [← polynomialInvariants_eq μ hα true] at hG
  obtain ⟨hp, hv⟩ := mem_blockInvariants.mp hG
  refine mem_blockInvariants.mpr ⟨mem_lastSpace.mpr ⟨G, hp, h⟩, ?_⟩
  intro i hi
  funext T
  rw [← (upper_restriction h i).2 T, hv i hi, Pi.smul_apply, Pi.smul_apply, h.2 T]

/-- Exact characterization of the allowed second component in Lemma 5.10. -/
theorem mem_invariantLast (hα : IsWeakComposition n α) {g : DescentFiber μ D → ColorField n} :
    g ∈ invariantLast μ s D α ↔ ∃ G ∈ invariantPolynomials μ s α, FiberLift true G g := by
  refine ⟨invariantLast_lift hα, ?_⟩
  rintro ⟨G, hG, h⟩
  exact h.invariantLast_of_fixed hα hG

end LeanSF.QtKostka
