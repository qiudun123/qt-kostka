module

public import Papers.QtKostka.TableauRelations

/-!
# The seminormal representation

The ambient calculation, tested only at standard tableaux, passes to
linear endomorphisms of the tableau space. The resulting algebra map
uses the same normalization as the filling actions.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- The tableau operators satisfy all the relations of Definition 4.1. -/
theorem tableauOperator_relations (lam : Nat.Partition n) :
    TypeAHecke.Relations n (tau n) (tableauOperator lam) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · apply LinearMap.ext
    intro f
    funext x
    have hf := extendTableau_lift f
    have he := contentExchange_square i (extendTableau lam f) x
    rw [((hf.exchange i).exchange i).2 x, (hf.exchange i).2 x, hf.2 x] at he
    exact he
  · apply LinearMap.ext
    intro f
    funext x
    have hf := extendTableau_lift f
    have he := contentExchange_braid hij (extendTableau lam f) x
    rw [(((hf.exchange i).exchange j).exchange i).2 x,
      (((hf.exchange j).exchange i).exchange j).2 x] at he
    exact he
  · apply LinearMap.ext
    intro f
    funext x
    have hf := extendTableau_lift f
    have he := congrFun
      (DFunLike.congr_fun (contentExchange_distant lam hij) (extendTableau lam f)) x.val
    simp only [Module.End.mul_apply] at he
    rw [((hf.exchange j).exchange i).2 x, ((hf.exchange i).exchange j).2 x] at he
    exact he

/-- The tableau representation over the exact cyclotomic field of the manuscript. -/
noncomputable def tableauAction (lam : Nat.Partition n) :
    TypeAHecke.Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) (TableauSpace lam) :=
  TypeAHecke.lift (tableauOperator_relations lam)

/-- Its simple generators are the prescribed content exchanges. -/
theorem tableauAction_generator (lam : Nat.Partition n) (i : Fin (n-1)) :
    tableauAction lam (TypeAHecke.generator n (tau n) i) = tableauOperator lam i :=
  TypeAHecke.lift_generator _ i

/-- Dimension of the tableau representation. -/
theorem finrank_tableauSpace (lam : Nat.Partition n) :
    Module.finrank (ColorField n) (TableauSpace lam) = Fintype.card (SYT lam) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact Module.finrank_pi (ColorField n)

end LeanSF.QtKostka
