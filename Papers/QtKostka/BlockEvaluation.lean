module

public import Papers.QtKostka.BlockMonomial

/-!
# Evaluations of the block monomials

For the chosen finite field we compute one actual Artin coordinate per
admissible vector. These coordinates are dual to the evaluated polynomials
and give independence in both invariant subspaces.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial Module
open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ} {μ : Nat.Partition n} {d : ℤ}

/-- Evaluation at the paper's coordinates of an arbitrary standard filling. -/
noncomputable def blockValue (μ : Nat.Partition n) (e : Admissible n α)
    (T : StandardWord n) : ColorField n :=
  eval (coordinates μ T) (blockMonomial (ColorField n) e)

/-- The coordinate permutation is the one sending labels of S to labels of T. -/
theorem coordinates_reindex (μ : Nat.Partition n) (S T : StandardWord n) :
    coordinates μ T ∘ (S.symm.trans T) = coordinates μ S := by
  funext i
  simp only [Function.comp_apply, Equiv.trans_apply, coordinates_apply, Equiv.symm_apply_apply]

/-- On any two refinements of the given word, the evaluations agree. -/
theorem blockValue_refinement (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (e : Admissible n α) {w : Fin n → Fin k} {S T : StandardWord n}
    (hs : IsRefinement α w S) (ht : IsRefinement α w T) :
    blockValue μ e S = blockValue μ e T := by
  have h := blockMonomial_rename (R := ColorField n) hα e (refinement_blockPerm hs ht)
  have he := congrArg (eval (coordinates μ T)) h
  rw [eval_rename, coordinates_reindex] at he
  exact he

/-- The functions lie in the required filtered invariant subspace, for either action. -/
theorem blockValue_mem (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (rev : Bool) {e : Admissible n α} (he : e ∈ lowAdmissible n d α) :
    blockValue μ e ∈ blockInvariants α (tau n) (fillingOperator μ rev) (fillingSpace μ d) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have h := (Finset.mem_filter.mp he).2
  have hd : 0 ≤ d := (Int.natCast_nonneg _).trans h
  rw [mem_blockInvariants, blockFixed_iff_refinements μ hα]
  refine ⟨(mem_fillingSpace μ hd _).mpr ⟨blockMonomial (ColorField n) e, ?_, fun _ => rfl⟩,
    fun w hw _ ht => blockValue_refinement μ hα e ht (standardize_refines hw)⟩
  exact (Int.ofNat_le.mpr (blockMonomial_totalDegree e)).trans h

/-- The expansion uses exactly the original Artin evaluation basis. -/
theorem blockValue_expansion (μ : Nat.Partition n) (e : Admissible n α) :
    blockValue μ e = ∑ u ∈ rearrangements e, fillingArtinBasis μ u := by
  funext T
  simp only [blockValue, blockMonomial, map_sum, map_prod, map_pow, eval_X,
    Finset.sum_apply, fillingArtinBasis_apply]

/-- The sorted monomial occurs once, and only in the corresponding element. -/
theorem blockValue_coordinate (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (e f : Admissible n α) :
    (fillingArtinBasis μ).coord f.val (blockValue μ e) = if e = f then 1 else 0 := by
  have hh : f.val ∈ rearrangements f := mem_rearrangements.mpr (rearranges_refl _ _)
  have he : f.val ∈ rearrangements e ↔ e = f :=
    ⟨fun h => rearrangements_unique hα h hh, fun h => h.symm ▸ hh⟩
  rw [blockValue_expansion, map_sum]
  simp only [Basis.coord_apply, Basis.repr_self_apply, Finset.sum_ite_eq', he]

/-- Regard the same function as an element of the claimed invariant subspace. -/
noncomputable def blockVector (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (rev : Bool) (d : ℤ) (e : ↥(lowAdmissible n d α)) :
    blockInvariants α (tau n) (fillingOperator μ rev) (fillingSpace μ d) :=
  ⟨blockValue μ e.val, blockValue_mem μ hα rev e.property⟩

/-- The Artin coordinates give independence at every cutoff. -/
theorem blockVector_independent (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (rev : Bool) (d : ℤ) : LinearIndependent (ColorField n) (blockVector μ hα rev d) := by
  apply LinearIndependent.of_comp
    (blockInvariants α (tau n) (fillingOperator μ rev) (fillingSpace μ d)).subtype
  apply Fintype.linearIndependent_iff.mpr
  intro g hg f
  change ∑ e : ↥(lowAdmissible n d α), g e • blockValue μ e.val = 0 at hg
  have he := congrArg ((fillingArtinBasis μ).coord f.val.val) hg
  simp only [map_sum, map_smul, blockValue_coordinate μ hα, map_zero, smul_eq_mul,
    ← Subtype.ext_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at he
  exact he

end LeanSF.QtKostka
