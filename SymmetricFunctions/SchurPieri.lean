module

public import SymmetricFunctions.PieriCoefficients

/-!
# Horizontal Pieri rule for the stable Schur basis

The ordinary Hall form reads the coefficient from an alphabet large
enough for the two shapes. The identity in the stable ring is then
recovered from the homogeneous Schur basis.
-/

@[expose] public section

namespace LeanSF.SymmetricFunction

open scoped Classical

variable (R : Type*) [CommRing R] [Algebra ℚ R] {m n r : ℕ}

/-- Hall coefficient of a Schur function times one complete function.
The strip may be empty. The argument μ is the smaller partition. -/
theorem hallForm_schur_mul_complete (μ : Nat.Partition m) (ν : Nat.Partition n)
    (h : m + r = n) :
    hallForm R (schur R ν) (schur R μ * complete R r) =
      if HorizontalStrip μ ν then 1 else 0 := by
  let N := max (partitionLength μ) (partitionLength ν)
  have hm : partitionLength μ ≤ N := le_max_left _ _
  have hn : partitionLength ν ≤ N := le_max_right _ _
  have he : (∑ i, partitionAlternantExponent ν N i) =
      (∑ i, partitionAlternantExponent μ N i) + r := by
    rw [partitionAlternantExponent_sum ν hn, partitionAlternantExponent_sum μ hm]
    omega
  rw [hallForm_schur_eq_alternant_coefficient R ν N hn, mul_comm (schur R μ),
    map_mul, Subalgebra.coe_mul, mul_assoc, specialize_schur_mul_staircaseAlternant R μ N hm,
    schurAlternant, coeff_complete_mul_powerAlternant R _ _ he, det_pieriMatrix R
      (partitionAlternantExponent_strictAnti ν N).antitone
      (partitionAlternantExponent_strictAnti μ N).antitone]
  exact if_congr ⟨horizontalStrip_of_pattern hm hn,fun hs => hs.pattern⟩ rfl rfl

/-- The horizontal Pieri rule. Each outer partition occurs once, precisely when
the new boxes lie in distinct columns. The degree equality avoids a transport
between types of partitions when the outer degree is given independently. -/
theorem schur_mul_complete (μ : Nat.Partition m) (h : m + r = n) :
    schur R μ * complete R r =
      ∑ ν : Nat.Partition n, if HorizontalStrip μ ν then schur R ν else 0 := by
  have hf : IsHomogeneous (schur R μ * complete R r) n :=
    h ▸ (schur_isHomogeneous R μ).mul (complete_isHomogeneous R r)
  let f : homogeneousSubmodule R n := ⟨_,hf⟩
  have he := congrArg (homogeneousSubmodule R n).subtype ((schurBasis R n).sum_repr f)
  simp only [map_sum, map_smul, Submodule.subtype_apply, schurBasis_coe] at he
  refine he.symm.trans (Finset.sum_congr rfl ?_)
  intro ν _
  rw [← hallForm_schur_eq_schurCoeff]
  change hallForm R (schur R ν) (schur R μ * complete R r) • _ = _
  rw [hallForm_schur_mul_complete R μ ν h]
  split_ifs <;> simp only [one_smul, zero_smul]

end LeanSF.SymmetricFunction
