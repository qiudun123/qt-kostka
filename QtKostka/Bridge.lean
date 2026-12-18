module

public import QtKostka.AlgebraBridge
public import QtKostka.WordBridge

public section

namespace QtKostka.Bridge
open Challenge

/-- The finite refinement retains all coefficients, including in alphabets smaller than n. -/
theorem refinement_eq {n : ℕ} (μ : Nat.Partition n) (D : Finset (Fin n)) (d m : ℕ) :
    refinedPolynomial K μ D d m =
      ∑ lam : Nat.Partition n, ((LeanSF.QtKostka.exactOdd lam μ d D).card : K) • s m lam := by
  have ex : Expands (LeanSF.QtKostka.refinedFunction K μ D d).val
      (fun lam => ((LeanSF.QtKostka.exactOdd lam μ d D).card : K)) :=
    (expands_iff _ _).mpr (funext fun lam => LeanSF.QtKostka.refinedFunction_repr_odd K lam μ D d)
  have e := ex m
  rw [letters_eq, LeanSF.QtKostka.specialize_refinedFunction] at e
  exact e

end QtKostka.Bridge
