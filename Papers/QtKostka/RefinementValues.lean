module

public import Papers.QtKostka.InternalSwitch
public import Papers.QtKostka.InvariantFunctions

/-!
# Functions constant on refinements

The eigenspace condition is independent of the polynomial degree. The
fixed-content result follows by restricting it to the polynomial filtration.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ} {w : Fin n → Fin k} {T U : StandardWord n}

/-- The whole refinement class is reached from the standardized word. -/
theorem refinement_reachable (h : IsRefinement α w T) :
    Relation.ReflTransGen (InternalStep α) (standardize w) T := by
  exact Relation.ReflTransGen.mono (r := Function.swap (InternalStep α))
    (fun _ _ hs => internalStep_symm hs) _ _ (Relation.reflTransGen_swap.mpr (refinement_path h))

/-- Conversely every internal path stays in its original word. -/
theorem IsRefinement.path (h : IsRefinement α w T)
    (hp : Relation.ReflTransGen (InternalStep α) T U) : IsRefinement α w U := by
  induction hp with
  | refl => exact h
  | tail _ ha ih =>
    obtain ⟨i, hi, rfl⟩ := ha
    exact ih.adjacent hi

/-- Equality on internal switches propagates along the entire path. -/
theorem internal_path_value {A : Type*} {f : StandardWord n → A}
    (hf : ∀ i, Internal α i → ∀ S, f (adjacentWord i S) = f S)
    (h : Relation.ReflTransGen (InternalStep α) T U) : f U = f T := by
  induction h with
  | refl => rfl
  | tail _ ha ih =>
    obtain ⟨i, hi, rfl⟩ := ha
    exact (hf i hi _).trans ih

/-- The values characterization on the whole ambient function space. -/
theorem blockFixed_iff_refinements (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (rev : Bool) (f : StandardWord n → ColorField n) :
    BlockFixed α (tau n) (fillingOperator μ rev) f ↔
      ∀ w : Fin n → Fin k, HasContent α w → ∀ T, IsRefinement α w T →
        f T = f (standardize w) := by
  constructor
  · intro hf v _ T h
    exact internal_path_value (fun i hi => (fillingOperator_fixed_iff μ rev i f).mp (hf i hi))
      (refinement_reachable h)
  · intro hf i hi
    apply (fillingOperator_fixed_iff μ rev i f).mpr
    intro T
    have h := underlyingWord_refines hα T
    have hv := hf _ (underlyingWord_content hα T)
    exact (hv _ (h.adjacent hi)).trans (hv _ h).symm

/-- Lemma 4.6 for each weak composition, either action and every filtration cutoff. -/
def RefinementValues : Prop :=
  ∀ (n k : ℕ) (μ : Nat.Partition n) (α : Fin k → ℕ), IsWeakComposition n α →
    ∀ (d : ℤ) (rev : Bool) (f : StandardWord n → ColorField n), f ∈ fillingSpace μ d →
      (f ∈ blockInvariants α (tau n) (fillingOperator μ rev) (fillingSpace μ d) ↔
        ∀ w : Fin n → Fin k, HasContent α w → ∀ T, IsRefinement α w T →
          f T = f (standardize w))

/-- A polynomial function is invariant precisely when every refinement
has the value at its standardized word. -/
theorem refinementValues : RefinementValues := by
  intro n k μ α hα d rev f hf
  rw [mem_blockInvariants, and_iff_right hf, blockFixed_iff_refinements μ hα]

end LeanSF.QtKostka
