module

public import Papers.QtKostka.FirstDegree

/-!
# Descent intervals and the first entry of an individual lift

Use the actual filling order. The lift and its restriction are kept
fixed throughout the comparison of their first entries.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {D : Finset (Fin n)} {d : ℤ}

/-- The descent key is weakly increasing along the order on all fillings. -/
theorem filling_descent_mono {T U : StandardWord n} (h : fillingKey μ T ≤ fillingKey μ U) :
    descentKey (descents μ T) ≤ descentKey (descents μ U) := by
  rcases h.eq_or_lt with h|h
  · rw [(fillingKey_injective μ) h]
  rcases (fillingKey_lt_iff _ _ _).mp h with h|⟨h,_⟩
  · exact h.le
  · rw [h]

/-- A descent fiber is an interval, also when empty. -/
theorem fiber_interval (μ : Nat.Partition n) (D : Finset (Fin n)) :
    let _ : LinearOrder (StandardWord n) := fillingOrder μ
    Set.OrdConnected {T : StandardWord n | descents μ T = D} := by
  let _ : LinearOrder (StandardWord n) := fillingOrder μ
  dsimp only
  constructor
  intro T hT U hU V h
  change descents μ T = D at hT
  change descents μ U = D at hU
  have h₁ := filling_descent_mono (μ := μ) (T := T) (U := V) h.1
  have h₂ := filling_descent_mono (μ := μ) (T := V) (U := U) h.2
  rw [hT] at h₁
  rw [hU] at h₂
  exact (descentKey_injective n) (le_antisymm h₂ h₁)

/-- Relative to any point in the interval, the preceding words outside are
precisely those with smaller descent sets. -/
theorem before_fiber_iff (T : DescentFiber μ D) (U : StandardWord n) :
    fillingKey μ U < fillingKey μ T.val ∧ descents μ U ≠ D ↔
      descentKey (descents μ U) < descentKey D := by
  rw [fillingKey_lt_iff,T.property]
  exact ⟨fun h => h.1.resolve_right (fun e => h.2 e.1),
    fun h => ⟨Or.inl h, fun he => h.ne (congrArg descentKey he)⟩⟩

/-- The condition on a given lift splits into earlier vanishing and first
position of that very restriction, not just existence of a different witness. -/
theorem isFirst_fiber_iff (f : StandardWord n → ColorField n) (T : DescentFiber μ D) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    let _ : LinearOrder (StandardWord n) := fillingOrder μ
    let _ : LinearOrder (DescentFiber μ D) := fiberOrder μ D
    IsFirst f T.val ↔
      (∀ S : StandardWord n, descentKey (descents μ S) < descentKey D → f S = 0) ∧
      IsFirst (fun U : DescentFiber μ D => f U.val) T := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (StandardWord n) := fillingOrder μ
  let _ : LinearOrder (DescentFiber μ D) := fiberOrder μ D
  dsimp only
  constructor
  · rintro ⟨hne,h⟩
    exact ⟨fun U hu => h U ((before_fiber_iff T U).mpr hu).1,hne,fun V hv =>
      h V.val ((fillingKey_lt_iff μ V.val T.val).mpr (.inr ⟨V.property.trans T.property.symm,hv⟩))⟩
  · rintro ⟨h,hne,ha⟩
    refine ⟨hne,fun S hs => ?_⟩
    have he := (fillingKey_lt_iff μ S T.val).mp hs
    rw [T.property] at he
    rcases he with he | ⟨he,hp⟩
    · exact h S he
    · exact ha ⟨S,he⟩ hp


end LeanSF.QtKostka
