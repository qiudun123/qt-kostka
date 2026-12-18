# Using the results

Open [ReadResults](../Examples/ReadResults.lean) for five small applications of the public
results and [PublicAPI](../Examples/PublicAPI.lean) for fifteen applications of the shared
mathematical interfaces. Both files are compiled by the clean audit.

## Direct use

```lean
import Papers.QtKostka.Main
open LeanSF.QtKostka LeanSF.CoefficientField
open scoped Classical

example {n : ℕ} (lam μ : Nat.Partition n) :
    modifiedKostka lam μ =
      ∑ w ∈ oddWords lam μ, q ^ inversion μ w.val * t ^ majorIndex μ w.val :=
  oddFormula n lam μ

example {n : ℕ} (lam μ : Nat.Partition n) (x : SYT lam) :
    degreeShift μ (tableauD μ x) ≤ cocharge x :=
  tableau_shift_le μ x
```

The index n can be zero. At a fixed shape, use `oddPolynomial_spec` for the equality with the
natural-coefficient polynomial and `modifiedKostka_at_one` for its evaluation. For a single
monomial or Schur coefficient start from `hhl_monomial` or `refinedFunction_repr_odd`.

## The separate specification

Import `Solution` to use the alternative statement names. Start with
`QtKostka.Challenge.column_exists_unique`, obtain its witness c, then apply
`QtKostka.Challenge.tableau_formula` to the chosen row index. The hypothesis on c is exactly
the definition of the independently characterized coordinate column. The bridge
`QtKostka.Bridge.column_iff` recovers each library coordinate.

## Find an exact type

The [manuscript index](MANUSCRIPT.md) links each result to the declaration and its type alias.
The [source inventory](../Verification/Declarations.json) maps all named constants to their
files. The audit produces `Types.json`, indexed by full name, together with `Graph.jsonl`.
For a small query the following works in a Lean file after importing `Solution`.

```lean
#check @LeanSF.QtKostka.tableauMatch_stat
#check @LeanSF.QtKostka.tableauBijection
#print LeanSF.QtKostka.TableauBijection
#print axioms QtKostka.Challenge.tableau_formula
```

Proof scripts are checked with implicit binder creation disabled. Finite enumeration instances
are local wherever a choice of alphabet or of an ordering is required.
