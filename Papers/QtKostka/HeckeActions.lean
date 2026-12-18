module

public import Papers.QtKostka.PolynomialExchange
public import Papers.QtKostka.FiberRelations

/-!
# The two Hecke actions of Proposition 4.3

We work at integer cutoffs, so the statements apply simultaneously to
degree d and to degree d-1 at the first step of the filtration.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial FunctionSpace

variable {n : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)} {d : ℤ}

/-- Formula (38) in either orientation, including negative degrees. -/
theorem fillingOperator_mem (rev : Bool) (i : Fin (n - 1))
    {F : StandardWord n → ColorField n} (hF : F ∈ fillingSpace μ d) :
    fillingOperator μ rev i F ∈ fillingSpace μ d := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  by_cases hd : 0 ≤ d
  · obtain ⟨p, hp, he⟩ := (mem_fillingSpace μ hd _).mp hF
    refine (mem_fillingSpace μ hd _).mpr
      ⟨polynomialExchange (tau n) (fromLetter_ne rev i) p,
        (Int.ofNat_le.mpr (polynomialExchange_degree _ _ _)).trans hp, ?_⟩
    intro T
    rw [show F = fun U => eval (coordinates μ U) p from funext he]
    exact (polynomialExchange_eval (RingHom.id _) (tau n) (fromLetter_ne rev i)
      (readingValues_injective μ) p T).symm
  · rw [fillingSpace_neg μ (lt_of_not_ge hd), Submodule.mem_bot] at hF ⊢
    rw [hF, map_zero]

/-- The first half of (41), from the same lift for degree and vanishing. -/
theorem fiberOperator_mem_first (i : Fin (n - 1))
    {f : DescentFiber μ D → ColorField n} (h : f ∈ firstSpace μ d D) :
    fiberOperator μ D false i f ∈ firstSpace μ d D := by
  obtain ⟨F, hp, hv, hf⟩ := mem_firstSpace.mp h
  have hl : FiberLift false F f := ⟨hv, hf⟩
  exact mem_firstSpace.mpr ⟨_, fillingOperator_mem false i hp, hl.exchange i⟩

/-- The second half of (41), using the opposite order of descent words. -/
theorem fiberOperator_mem_last (i : Fin (n - 1))
    {g : DescentFiber μ D → ColorField n} (h : g ∈ lastSpace μ d D) :
    fiberOperator μ D true i g ∈ lastSpace μ d D := by
  obtain ⟨G, hp, hv, hg⟩ := mem_lastSpace.mp h
  have hl : FiberLift true G g := ⟨hv, hg⟩
  exact mem_lastSpace.mpr ⟨_, fillingOperator_mem true i hp, hl.exchange i⟩

/-- A generator family extends to a unital left action of the presented algebra. -/
def GivesAction {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (n : ℕ) (t : K) (U : Fin (n - 1) → Module.End K V) : Prop :=
  ∃ ρ : TypeAHecke.Hecke n t →ₐ[K] Module.End K V, ∀ i, ρ (TypeAHecke.generator n t i) = U i

/-- The pairing characterization of the adjoint in (42). -/
def ExchangeAdjoint {K A : Type*} [Field K] [Fintype A] (t : K)
    (S H : Module.End K (A → K)) : Prop :=
  ∀ f g, pairing K A ((t - 1) • f - S f) g = pairing K A f (H g)

/-- Converting the sum of pairings into the adjoint formula. -/
theorem exchangeAdjoint_of_sum {K A : Type*} [Field K] [Fintype A] {t : K}
    {S H : Module.End K (A → K)}
    (h : ∀ f g, pairing K A (S f) g + pairing K A f (H g) = (t - 1) * pairing K A f g) :
    ExchangeAdjoint t S H := by
  intro f g
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    ← h, add_sub_cancel_left]

/-- Proposition 4.3, with both representations, all filtration inclusions
and both adjoint identities. The two Boolean values are S and S-hat. -/
def HeckeActions : Prop :=
  ∀ (n : ℕ) (μ : Nat.Partition n) (D : Finset (Fin n)),
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    (∀ rev, GivesAction n (tau n) (fillingOperator μ rev) ∧
      GivesAction n (tau n) (fiberOperator μ D rev)) ∧
    (∀ (i : Fin (n - 1)) (d : ℤ),
      (∀ rev, ∀ F ∈ fillingSpace μ d, fillingOperator μ rev i F ∈ fillingSpace μ d) ∧
      (∀ f ∈ firstSpace μ d D, fiberOperator μ D false i f ∈ firstSpace μ d D) ∧
      (∀ g ∈ lastSpace μ d D, fiberOperator μ D true i g ∈ lastSpace μ d D)) ∧
    (∀ i : Fin (n - 1),
      ExchangeAdjoint (tau n) (fillingOperator μ false i) (fillingOperator μ true i) ∧
      ExchangeAdjoint (tau n) (fiberOperator μ D false i) (fiberOperator μ D true i))

/-- The full statement holds even for an empty descent fiber. -/
theorem heckeActions : HeckeActions := by
  intro n μ D
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  refine ⟨fun rev => ?_, fun i d => ?_, fun i => ?_⟩
  · exact ⟨⟨fillingAction μ rev, fillingAction_generator μ rev⟩,
      ⟨fiberAction μ D rev, fiberAction_generator μ D rev⟩⟩
  · exact ⟨fun rev _ h => fillingOperator_mem rev i h, fun _ h => fiberOperator_mem_first i h,
      fun _ h => fiberOperator_mem_last i h⟩
  · exact ⟨exchangeAdjoint_of_sum (fillingOperator_adjoint μ i),
      exchangeAdjoint_of_sum (fiberOperator_adjoint i)⟩

end LeanSF.QtKostka
