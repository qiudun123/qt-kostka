module

public import Papers.QtKostka.MarkedCuts

/-!
# Transfer from ordinary words to the two signed alphabets

Expand in the existing homogeneous power basis. Once a set of cuts
represents the ordinary specialization in sufficiently many variables,
its signed value is forced for either of the two orderings.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField FundamentalWords FundamentalPolynomials
open SignedAlphabet FundamentalShuffle FundamentalSymmetricCompatibility
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {A : Type} [Fintype A] [LinearOrder A]

/-- Power products retain the same coefficients in both evaluations. -/
theorem markedCuts_basis (i : Fin 2) (e : Fin k × Bool ≃ A) (lam : Nat.Partition n) :
    MarkedCuts i e n (powerBasis RationalFunction n lam).val := by
  have aux (s : Finset (Fin (partitionLength lam))) :
      MarkedCuts i e (∑ j ∈ s, partitionRow lam j)
        (∏ j ∈ s, powerSumAux RationalFunction (partitionRow lam j)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty]
      exact markedCuts_one i e
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact (markedCuts_power i e ⟨partitionRow lam j,partitionRow_pos lam j⟩).mul ih
  rw [powerBasis_eq_product, powerProduct, ← partitionRow_multiset lam, Multiset.map_coe,
    Multiset.prod_coe, ← List.ofFn_comp', List.prod_ofFn]
  simpa only [partitionRow_sum, Function.comp_apply] using aux Finset.univ

/-- Joint realization for every homogeneous symmetric function. -/
theorem markedCuts_homogeneous (i : Fin 2) (e : Fin k × Bool ≃ A)
    (f : homogeneousSubmodule RationalFunction n) : MarkedCuts i e n f.val := by
  let b := powerBasis RationalFunction n
  choose c hc hd using markedCuts_basis (n := n) i e
  have he : f.val = ∑ lam, b.repr f lam • (b lam).val := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using
      (congrArg (homogeneousSubmodule RationalFunction n).subtype (b.sum_repr f)).symm
  refine ⟨∑ lam, b.repr f lam • c lam, ?_, ?_⟩
  · rw [he]
    simp only [map_sum, map_smul, hc, b]
  · rw [he]
    simp only [map_sum, map_smul, hd, b]

/-- Determine the signed value from an ordinary expansion, with an explicit size hypothesis. -/
theorem orderedRealize_eq_difference (i : Fin 2) (e : Fin k × Bool ≃ A) (h : n ≤ k)
    (f : homogeneousSubmodule RationalFunction n) (c : Cuts n → RationalFunction)
    (hc : ordinaryRealize k n c = readAlphabet k f.val) :
    orderedRealize (markWeight i e) n c = readDifference k i f.val := by
  obtain ⟨d,hd,hs⟩ := markedCuts_homogeneous i e f
  rw [fillingCuts_injective h (hc.trans hd.symm), hs]

end LeanSF.QtKostka
