module

public import Papers.QtKostka.FirstRefinement
public import Papers.QtKostka.InvariantExact

/-!
# Invariant lifts from a descent fiber

The source of restriction is exactly the intersection imposing the
degree cutoff and vanishing on one side of the descent word. The
triangularity of the operators makes it a stable submodule.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)} {d : ℤ}
  {α : Fin k → ℕ} {rev : Bool}

/-- The full space of allowed polynomial lifts on the chosen side of a descent set. -/
noncomputable def liftSpace (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℤ) (rev : Bool) :
    Submodule (ColorField n) (StandardWord n → ColorField n) :=
  fillingSpace μ d ⊓ vanishingSpace (fun T => beforeCut rev (descents μ T) D)

/-- The original filtration and the vanishing condition hold together. -/
theorem mem_liftSpace {F : StandardWord n → ColorField n} :
    F ∈ liftSpace μ D d rev ↔ F ∈ fillingSpace μ d ∧
      ∀ T : StandardWord n, beforeCut rev (descents μ T) D → F T = 0 := Iff.rfl

/-- The appropriate Hecke action preserves the whole space of lifts. -/
theorem liftSpace_stable (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℤ) (rev : Bool) :
    GeneratorStable (fillingOperator μ rev) (liftSpace μ D d rev) := by
  intro i F hf
  obtain ⟨hp, hv⟩ := mem_liftSpace.mp hf
  exact mem_liftSpace.mpr ⟨fillingOperator_mem _ _ hp, fillingOperator_vanish hv i⟩

/-- Restrict an allowed lift to its fiber. -/
noncomputable def restrictLift (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℤ) (rev : Bool) :
    liftSpace μ D d rev →ₗ[ColorField n] (DescentFiber μ D → ColorField n) :=
  (LinearMap.funLeft (ColorField n) (ColorField n) (fun T : DescentFiber μ D => T.val)).comp
    (liftSpace μ D d rev).subtype

/-- Restriction is equivariant for the full action, in particular for all internal indices. -/
theorem restrictLift_commute (i : Fin (n - 1)) (F : liftSpace μ D d rev) :
    restrictLift μ D d rev (restrictedGenerators (liftSpace_stable μ D d rev) i F) =
      fiberOperator μ D rev i (restrictLift μ D d rev F) := by
  have h : FiberLift rev F.val (restrictLift μ D d rev F) :=
    ⟨(mem_liftSpace.mp F.property).2, fun _ => rfl⟩
  exact funext (h.exchange i).2

/-- Invariance, whether in F or G, can be realized on the same side and at the same degree. -/
theorem invariant_fiberLift {f : DescentFiber μ D → ColorField n}
    (hg : BlockFixed α (tau n) (fiberOperator μ D rev) f)
    (hf : ∃ F ∈ fillingSpace μ d, FiberLift rev F f) :
    ∃ F ∈ blockInvariants α (tau n) (fillingOperator μ rev) (fillingSpace μ d),
      FiberLift rev F f := by
  obtain ⟨F, hp, hv, he⟩ := hf
  have h := restrictedGenerators_relations (fillingOperator_relations μ rev)
    (liftSpace_stable μ D d rev)
  obtain ⟨G, hG, hi⟩ := invariant_lift h (restrictLift μ D d rev)
    (fun i _ v => restrictLift_commute i v) hg
    ⟨⟨F, mem_liftSpace.mpr ⟨hp, hv⟩⟩, funext he⟩
  obtain ⟨hd, hz⟩ := mem_liftSpace.mp G.property
  refine ⟨G.val, mem_blockInvariants.mpr ⟨hd, ?_⟩, hz, congrFun hG⟩
  intro i hu
  exact congrArg Subtype.val (hi i hu)

/-- Notation for invariants on all polynomial functions with the first action. -/
noncomputable def invariantPolynomials (μ : Nat.Partition n) (d : ℤ) (α : Fin k → ℕ) :
    Submodule (ColorField n) (StandardWord n → ColorField n) :=
  blockInvariants α (tau n) (fillingOperator μ false) (fillingSpace μ d)

/-- The invariant part of F in the ambient fiber function space. -/
noncomputable def invariantFirst (μ : Nat.Partition n) (d : ℤ) (D : Finset (Fin n))
    (α : Fin k → ℕ) : Submodule (ColorField n) (DescentFiber μ D → ColorField n) :=
  blockInvariants α (tau n) (fiberOperator μ D false) (firstSpace μ d D)

/-- The invariant lifting assertion used in the proof of Lemma 4.7. -/
theorem invariantFirst_lift {g : DescentFiber μ D → ColorField n}
    (hg : g ∈ invariantFirst μ d D α) :
    ∃ F ∈ invariantPolynomials μ d α, FiberLift false F g := by
  obtain ⟨h, hf⟩ := mem_blockInvariants.mp hg
  obtain ⟨F, hp, hv, he⟩ := mem_firstSpace.mp h
  exact invariant_fiberLift hf ⟨F, hp, hv, he⟩

/-- In the reverse direction a lift invariant on the ambient space restricts to an invariant. -/
theorem FiberLift.invariantFirst_of_fixed {F : StandardWord n → ColorField n}
    {g : DescentFiber μ D → ColorField n} (h : FiberLift false F g)
    (hf : F ∈ invariantPolynomials μ d α) : g ∈ invariantFirst μ d D α := by
  obtain ⟨hp, hi⟩ := mem_blockInvariants.mp hf
  refine mem_blockInvariants.mpr ⟨mem_firstSpace.mpr ⟨F, hp, h⟩, ?_⟩
  intro i hin
  funext T
  rw [← (h.exchange i).2 T, hi i hin, Pi.smul_apply, h.2 T, Pi.smul_apply]

end LeanSF.QtKostka
