module

public import Papers.QtKostka.ExchangeDescent

/-!
# The action on a descent fiber

Extension by zero is used to define the operator. Each generator is compatible
with the restriction of any lift vanishing strictly before the fixed descent
word in the appropriate orientation.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)} {rev : Bool}

/-- Linear extension by zero outside a fixed descent set. -/
noncomputable def extendFiber (μ : Nat.Partition n) (D : Finset (Fin n)) :
    (DescentFiber μ D → ColorField n) →ₗ[ColorField n] (StandardWord n → ColorField n) where
  toFun f T := if h : descents μ T = D then f ⟨T, h⟩ else 0
  map_add' f g := by
    funext T
    by_cases h : descents μ T = D <;> simp [h]
  map_smul' a f := by
    funext T
    by_cases h : descents μ T = D <;> simp [h]

/-- On its own fiber the extension agrees with the function. -/
theorem extendFiber_on (f : DescentFiber μ D → ColorField n) (T : DescentFiber μ D) :
    extendFiber μ D f T.val = f T := by
  change (if h : descents μ T.val = D then f ⟨T.val, h⟩ else 0) = f T
  rw [dite_eq_left T.property]

/-- The extension vanishes at every other descent set. -/
theorem extendFiber_off (f : DescentFiber μ D → ColorField n) {T : StandardWord n}
    (h : descents μ T ≠ D) : extendFiber μ D f T = 0 :=
  dite_eq_right h

/-- Either generator on the fiber, following the convention in Definition 4.2. -/
noncomputable def fiberOperator (μ : Nat.Partition n) (D : Finset (Fin n))
    (rev : Bool) (i : Fin (n - 1)) : Module.End (ColorField n) (DescentFiber μ D → ColorField n) :=
  (LinearMap.funLeft (ColorField n) (ColorField n) (fun T : DescentFiber μ D => T.val)).comp
    ((fillingOperator μ rev i).comp (extendFiber μ D))

/-- Pointwise formula on the fiber, with a zero value when the switch leaves it. -/
theorem fiberOperator_apply (rev : Bool) (i : Fin (n - 1))
    (f : DescentFiber μ D → ColorField n) (T : DescentFiber μ D) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    let x := coordinates μ T.val (fromLetter rev i)
    let y := coordinates μ T.val (toLetter rev i)
    fiberOperator μ D rev i f T =
      ((tau n - 1) * y * f T + (y - tau n * x) *
        (if h : descents μ (adjacentWord i T.val) = D then f ⟨adjacentWord i T.val, h⟩ else 0)) /
          (y - x) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  change fillingOperator μ rev i (extendFiber μ D f) T.val = _
  rw [(fillingOperator_apply μ rev i _ _).2, extendFiber_on]
  rfl

/-- The two simultaneous conditions on an ambient lift of a fiber function. -/
def FiberLift (rev : Bool) (F : StandardWord n → ColorField n)
    (f : DescentFiber μ D → ColorField n) : Prop :=
  (∀ T : StandardWord n, beforeCut rev (descents μ T) D → F T = 0) ∧
  ∀ T : DescentFiber μ D, F T.val = f T

/-- Every function has a lift in either direction, without a degree constraint. -/
theorem extendFiber_lift (rev : Bool) (f : DescentFiber μ D → ColorField n) :
    FiberLift rev (extendFiber μ D f) f := by
  refine ⟨fun T h => extendFiber_off _ ?_, extendFiber_on f⟩
  intro e
  rw [e] at h
  cases rev <;> exact lt_irrefl _ h

/-- Intertwining for every lift, without requiring that it vanish on the far side. -/
theorem FiberLift.exchange {F : StandardWord n → ColorField n}
    {f : DescentFiber μ D → ColorField n} (hf : FiberLift rev F f) (i : Fin (n - 1)) :
    FiberLift rev (fillingOperator μ rev i F) (fiberOperator μ D rev i f) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  refine ⟨fillingOperator_vanish hf.1 i, ?_⟩
  intro T
  change fillingOperator μ rev i F T.val = fillingOperator μ rev i (extendFiber μ D f) T.val
  by_cases hb : beforeCut rev (descents μ T.val) (descents μ (adjacentWord i T.val))
  · rw [fillingOperator_vertical (adjacent_vertical hb),
      fillingOperator_vertical (adjacent_vertical hb), hf.2 T, extendFiber_on]
  have he : F (adjacentWord i T.val) = extendFiber μ D f (adjacentWord i T.val) := by
    by_cases h : descents μ (adjacentWord i T.val) = D
    · let U : DescentFiber μ D := ⟨adjacentWord i T.val, h⟩
      exact (hf.2 U).trans (extendFiber_on f U).symm
    · rw [T.property] at hb
      rw [extendFiber_off f h, hf.1 _ ((beforeCut_cases rev h).resolve_right hb)]
  rw [(fillingOperator_apply μ rev i F T.val).2,
    (fillingOperator_apply μ rev i (extendFiber μ D f) T.val).2, hf.2 T, extendFiber_on]
  unfold adjacentWord at he
  rw [he]

end LeanSF.QtKostka
