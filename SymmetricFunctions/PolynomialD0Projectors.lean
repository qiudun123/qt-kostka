module

public import SymmetricFunctions.SemilinearPolynomialAction
public import SymmetricFunctions.CoefficientSemilinearMap
public import SymmetricFunctions.PolynomialMacdonaldModes
public import SymmetricFunctions.DiagramCandidatePolynomial

/-! Genuine denominator-free D0 projector polynomials and operators over Q[q,t]. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def parameterClearedD0Polynomial (n : ℕ) (μ : Nat.Partition n) :
    Polynomial ParameterPolynomial :=
  ∏ ν ∈ Finset.univ.erase μ, (Polynomial.X - Polynomial.C (partitionCandidatePolynomial ν))

theorem polynomialEmbedding_parameterClearedD0Polynomial (n : ℕ) (μ : Nat.Partition n) :
    (parameterClearedD0Polynomial n μ).map (algebraMap ParameterPolynomial RationalFunction) =
      ∏ ν ∈ Finset.univ.erase μ, (Polynomial.X - Polynomial.C (partitionCandidateEigenvalue ν)) := by
  simp only [parameterClearedD0Polynomial, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, polynomialEmbedding_partitionCandidatePolynomial]

noncomputable def homogeneousParameterD0 (n : ℕ) :
    Module.End ParameterPolynomial (homogeneousSubmodule ParameterPolynomial n) where
  toFun f := ⟨parameterPolynomialD 0 f.val, by
    have h := parameterPolynomialD_isHomogeneous 0 f.property
    rw [add_zero, Int.toNat_natCast] at h
    exact h⟩
  map_add' f g := Subtype.ext ((parameterPolynomialD 0).map_add f.val g.val)
  map_smul' r f := Subtype.ext ((parameterPolynomialD 0).map_smul r f.val)

@[simp] theorem homogeneousParameterD0_coe (n : ℕ)
    (f : homogeneousSubmodule ParameterPolynomial n) :
    (homogeneousParameterD0 n f).val = parameterPolynomialD 0 f.val := rfl

noncomputable def parameterPolynomialClearedProjection (n : ℕ) (μ : Nat.Partition n) :
    Module.End ParameterPolynomial (SymmetricFunction ParameterPolynomial) :=
  Polynomial.aeval (parameterPolynomialD 0) (parameterClearedD0Polynomial n μ)

noncomputable def parameterClearedProjection (n : ℕ) (μ : Nat.Partition n) :
    Module.End ParameterPolynomial (homogeneousSubmodule ParameterPolynomial n) :=
  Polynomial.aeval (homogeneousParameterD0 n) (parameterClearedD0Polynomial n μ)

theorem homogeneousParameterD0_aeval_coe (n : ℕ) (p : Polynomial ParameterPolynomial)
    (f : homogeneousSubmodule ParameterPolynomial n) :
    (Polynomial.aeval (homogeneousParameterD0 n) p f).val =
      Polynomial.aeval (parameterPolynomialD 0) p f.val := by
  simpa only [Polynomial.map_id, Submodule.subtype_apply] using
    semilinear_aeval_apply (RingHom.id ParameterPolynomial)
    (homogeneousSubmodule ParameterPolynomial n).subtype (homogeneousParameterD0 n)
    (parameterPolynomialD 0) (homogeneousParameterD0_coe n) p f

theorem parameterClearedProjection_coe (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule ParameterPolynomial n) :
    (parameterClearedProjection n μ f).val = parameterPolynomialClearedProjection n μ f.val :=
  homogeneousParameterD0_aeval_coe n (parameterClearedD0Polynomial n μ) f

theorem parameterPolynomialClearedProjection_isHomogeneous (n : ℕ) (μ : Nat.Partition n)
    {f : SymmetricFunction ParameterPolynomial} (hf : IsHomogeneous f n) :
    IsHomogeneous (parameterPolynomialClearedProjection n μ f) n := by
  have h : IsHomogeneous (parameterClearedProjection n μ ⟨f, hf⟩).val n :=
    (parameterClearedProjection n μ ⟨f, hf⟩).property
  simpa only [parameterClearedProjection_coe] using h

end LeanSF.CoefficientField
