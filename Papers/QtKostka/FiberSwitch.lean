module

public import Papers.QtKostka.Restriction

/-!
# Complementation on the two restriction spaces

The complement operation on standard words acts on the ambient polynomial
filtration by renaming the variables. We first construct both directions on
functions, then restrict the linear equivalence to the subspaces of interest.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)} {d : ℤ}

/-- Renaming variables by reversal realizes the complement on polynomial functions.
All integer cutoffs are allowed. -/
theorem complement_mem_fillingSpace {F : StandardWord n → ColorField n}
    (h : F ∈ fillingSpace μ d) : (fun T => F (complementWord T)) ∈ fillingSpace μ d := by
  by_cases hd : 0 ≤ d
  · obtain ⟨p, hp, he⟩ := (mem_fillingSpace μ hd F).mp h
    refine (mem_fillingSpace μ hd _).mpr ⟨MvPolynomial.rename Fin.rev p, ?_, ?_⟩
    · have hle := MvPolynomial.totalDegree_rename_le Fin.rev p
      exact (Int.ofNat_le.mpr hle).trans hp
    · intro T
      rw [he, MvPolynomial.eval_rename]
      rfl
  · rw [fillingSpace_neg μ (lt_of_not_ge hd), Submodule.mem_bot] at h ⊢
    rw [h]
    rfl

/-- Substituting the reflected filling twice preserves the ambient space in both directions. -/
theorem complement_mem_fillingSpace_iff {F : StandardWord n → ColorField n} :
    (fun T => F (complementWord T)) ∈ fillingSpace μ d ↔ F ∈ fillingSpace μ d := by
  refine ⟨fun h => ?_, complement_mem_fillingSpace⟩
  simpa only [complementWord_twice] using complement_mem_fillingSpace h

/-- Pullback by the complement bijection on descent fibers. -/
noncomputable def switchFunctions (hD : D ⊆ descentDomain μ) :
    (DescentFiber μ D → ColorField n) ≃ₗ[ColorField n]
      (DescentFiber μ (complementDescents μ D) → ColorField n) :=
  LinearEquiv.funCongrLeft _ _ (complementFiber hD).symm

/-- The pullback on ambient functions has the evaluation rule of Equation (31). -/
theorem switchFunctions_apply (hD : D ⊆ descentDomain μ) (g : DescentFiber μ D → ColorField n)
    (T : DescentFiber μ (complementDescents μ D)) :
    switchFunctions hD g T = g ((complementFiber hD).symm T) := rfl

/-- A later-vanishing lift becomes an earlier-vanishing lift. -/
theorem switchFunctions_mem_first (hD : D ⊆ descentDomain μ)
    {g : DescentFiber μ D → ColorField n} (hg : g ∈ lastSpace μ d D) :
    switchFunctions hD g ∈ firstSpace μ d (complementDescents μ D) := by
  obtain ⟨G, h, h0, he⟩ := mem_lastSpace.mp hg
  refine mem_firstSpace.mpr ⟨_, complement_mem_fillingSpace h, ?_, ?_⟩
  · intro T hT
    apply h0
    rw [descents_complement]
    have hc : complementDescents μ D ⊆ descentDomain μ := Finset.sdiff_subset
    have he' := complementDescents_lt_of_lt hc hT
    rwa [complementDescents_twice hD] at he'
  · intro T
    exact he ((complementFiber hD).symm T)

/-- Pulling back in the inverse direction exchanges the vanishing conditions again. -/
theorem switchFunctions_symm_mem_last (hD : D ⊆ descentDomain μ)
    {f : DescentFiber μ (complementDescents μ D) → ColorField n}
    (hf : f ∈ firstSpace μ d (complementDescents μ D)) :
    (switchFunctions hD).symm f ∈ lastSpace μ d D := by
  obtain ⟨F, h, h0, he⟩ := mem_firstSpace.mp hf
  refine mem_lastSpace.mpr ⟨_, complement_mem_fillingSpace h, ?_, ?_⟩
  · intro T hT
    apply h0
    rw [descents_complement]
    exact complementDescents_lt_of_lt (descents_subset μ T).1 hT
  · intro T
    exact he (complementFiber hD T)

/-- The image of G is the entire corresponding F. -/
theorem map_lastSpace_eq_firstSpace (hD : D ⊆ descentDomain μ) (d : ℤ) :
    (lastSpace μ d D).map (switchFunctions hD).toLinearMap =
      firstSpace μ d (complementDescents μ D) := by
  ext f
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact switchFunctions_mem_first hD hg
  · intro hf
    exact ⟨_, switchFunctions_symm_mem_last hD hf, (switchFunctions hD).apply_symm_apply _⟩

/-- The linear isomorphism between the two actual restriction spaces. -/
noncomputable def switchEquiv (hD : D ⊆ descentDomain μ) (d : ℤ) :
    lastSpace μ d D ≃ₗ[ColorField n] firstSpace μ d (complementDescents μ D) :=
  (switchFunctions hD).ofSubmodules _ _ (map_lastSpace_eq_firstSpace hD d)

/-- Its formula on individual functions and fillings. -/
theorem switchEquiv_apply (hD : D ⊆ descentDomain μ) (d : ℤ) (g : lastSpace μ d D)
    (T : DescentFiber μ (complementDescents μ D)) :
    (switchEquiv hD d g).val T = g.val ((complementFiber hD).symm T) := rfl

/-- Claim 3.9.1 with the prescribed degree and pointwise formula. -/
def SwitchClaim : Prop :=
  ∀ (n : ℕ) (μ : Nat.Partition n) (D : Finset (Fin n)) (hD : D ⊆ descentDomain μ)
    (d : ℤ), -1 ≤ d → d ≤ (n.choose 2 : ℤ) →
    ∃ e : lastSpace μ ((n.choose 2 : ℤ) - d - 1) D ≃ₗ[ColorField n]
        firstSpace μ ((n.choose 2 : ℤ) - d - 1) (complementDescents μ D),
      ∀ g T, (e g).val T = g.val ((complementFiber hD).symm T)

/-- The switch in the proof of Corollary 3.9, including the zero-space case. -/
theorem switchClaim : SwitchClaim := by
  intro n μ D hD d _ _
  exact ⟨switchEquiv hD _, switchEquiv_apply hD _⟩

end LeanSF.QtKostka
