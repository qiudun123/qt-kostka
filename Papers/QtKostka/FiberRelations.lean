module

public import Papers.QtKostka.FiberExchange
public import Papers.QtKostka.ExchangePairing

/-!
# Hecke relations and adjointness on each descent fiber

Products are restricted by lifting once, then applying compatibility
successively. Pairings are restricted using support of the other factor.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace

variable {n : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)}

/-- The two generator families on every descent fiber satisfy the defining equations. -/
theorem fiberOperator_relations (μ : Nat.Partition n) (D : Finset (Fin n)) (rev : Bool) :
    TypeAHecke.Relations n (tau n) (fiberOperator μ D rev) := by
  obtain ⟨hq, hb, hd⟩ := fillingOperator_relations μ rev
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · apply LinearMap.ext
    intro f
    funext T
    have hf := extendFiber_lift rev f
    have ht := congrFun (DFunLike.congr_fun (hq i) (extendFiber μ D f)) T.val
    change fillingOperator μ rev i (fillingOperator μ rev i (extendFiber μ D f)) T.val =
      (tau n - 1) * fillingOperator μ rev i (extendFiber μ D f) T.val +
      tau n * extendFiber μ D f T.val at ht
    rw [((hf.exchange i).exchange i).2 T, (hf.exchange i).2 T, hf.2 T] at ht
    exact ht
  · apply LinearMap.ext
    intro f
    funext T
    have hf := extendFiber_lift rev f
    have ht := congrFun (DFunLike.congr_fun (hb i j hij) (extendFiber μ D f)) T.val
    simp only [Module.End.mul_apply] at ht
    rw [(((hf.exchange i).exchange j).exchange i).2 T,
      (((hf.exchange j).exchange i).exchange j).2 T] at ht
    exact ht
  · apply LinearMap.ext
    intro f
    funext T
    have hf := extendFiber_lift rev f
    have ht := congrFun (DFunLike.congr_fun (hd i j hij) (extendFiber μ D f)) T.val
    simp only [Module.End.mul_apply] at ht
    rw [((hf.exchange j).exchange i).2 T, ((hf.exchange i).exchange j).2 T] at ht
    exact ht

/-- The two left actions on a fiber. -/
noncomputable def fiberAction (μ : Nat.Partition n) (D : Finset (Fin n)) (rev : Bool) :
    TypeAHecke.Hecke n (tau n) →ₐ[ColorField n]
      Module.End (ColorField n) (DescentFiber μ D → ColorField n) :=
  TypeAHecke.lift (fiberOperator_relations μ D rev)

/-- Their generators are precisely the zero-extension formulas. -/
theorem fiberAction_generator (μ : Nat.Partition n) (D : Finset (Fin n))
    (rev : Bool) (i : Fin (n - 1)) :
    fiberAction μ D rev (TypeAHecke.generator n (tau n) i) = fiberOperator μ D rev i :=
  TypeAHecke.lift_generator _ i

/-- The pairing of opposite lifts has no contribution away from the common fiber. -/
theorem FiberLift.pairing_eq {F G : StandardWord n → ColorField n}
    {f g : DescentFiber μ D → ColorField n} (hf : FiberLift false F f) (hg : FiberLift true G g) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    pairing (ColorField n) _ F G = pairing (ColorField n) _ f g := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  rw [pairing_apply, pairing_apply, sum_mul_eq_fiberSum (μ := μ) (D := D) hf.1 hg.1]
  simp only [hf.2, hg.2]

/-- Equation (42) on the actual fiber, with no restriction on its size. -/
theorem fiberOperator_adjoint (i : Fin (n - 1)) (f g : DescentFiber μ D → ColorField n) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    pairing (ColorField n) _ (fiberOperator μ D false i f) g +
      pairing (ColorField n) _ f (fiberOperator μ D true i g) =
      (tau n - 1) * pairing (ColorField n) _ f g := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have hf := extendFiber_lift false f
  have hg := extendFiber_lift true g
  have h := fillingOperator_adjoint μ i (extendFiber μ D f) (extendFiber μ D g)
  dsimp only at h
  rw [(hf.exchange i).pairing_eq hg, hf.pairing_eq (hg.exchange i), hf.pairing_eq hg] at h
  exact h

end LeanSF.QtKostka
