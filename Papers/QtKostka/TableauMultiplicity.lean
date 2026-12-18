module

public import Papers.QtKostka.TableauDualMultiplicity

/-!
# Multiplicities in a single tableau representation

The corner in the corresponding representation is the line spanned
by the distinguished delta vector. The other diagonal corners vanish.
This computes all the pairwise intertwiner dimensions.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}

/-- The corner at the matching block is a line. -/
theorem tableau_space_range (lam : Nat.Partition n) :
    multiplicitySpace (tableauAction lam) lam =
      Submodule.span (ColorField n) {tableauDelta (baseTableau lam)} := by
  ext f
  rw [multiplicitySpace, LinearMap.mem_range, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,(tableauUnit_vector _ _ _).symm⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c • tableauDelta (baseTableau lam),by rw [map_smul, tableauUnit_delta]⟩

/-- The dimension of a tableau corner is the Kronecker delta. -/
theorem tableauMultiplicity_tableau (μ lam : Nat.Partition n) :
    tableauMultiplicity (tableauAction μ) lam = if μ = lam then 1 else 0 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  unfold tableauMultiplicity
  by_cases h : μ = lam
  · subst μ
    have hn : tableauDelta (baseTableau lam) ≠ 0 := by
      intro he
      have h₁ := congrFun he (baseTableau lam)
      rw [tableauDelta, ite_eq_left rfl, Pi.zero_apply] at h₁
      exact one_ne_zero h₁
    rw [ite_eq_left rfl, tableau_space_range, finrank_span_singleton hn]
  rw [ite_eq_right h, multiplicitySpace, tableauUnit_off _ _ h, LinearMap.range_zero,
    finrank_bot]

/-- All Hom dimensions between the tableau representations, including endomorphisms. -/
theorem tableauHom_tableau (lam μ : Nat.Partition n) :
    Module.finrank (ColorField n) (heckeHom (tableauAction lam) (tableauAction μ)) =
      if μ = lam then 1 else 0 := by
  rw [finrank_tableauEvaluation, tableauMultiplicity_tableau]

/-- Only equal shapes can admit an intertwining linear equivalence. -/
theorem tableauShape_unique (e : TableauSpace lam ≃ₗ[ColorField n] TableauSpace μ)
    (he : e.toLinearMap ∈ heckeHom (tableauAction lam) (tableauAction μ)) : lam = μ := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  by_contra hn
  let x := baseTableau lam
  have hh := mem_heckeHom.mp he (tableauUnit x x) (tableauDelta x)
  rw [tableauUnit_delta, tableauUnit_off x x (Ne.symm hn), LinearMap.zero_apply] at hh
  have hz := congrFun (e.injective (hh.trans (map_zero e).symm)) x
  rw [tableauDelta, ite_eq_left rfl, Pi.zero_apply] at hz
  exact one_ne_zero hz

end LeanSF.QtKostka
