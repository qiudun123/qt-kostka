module

public import SymmetricFunctions.CoefficientField

/-! The faithful natural-coefficient q,t polynomial subsemiring of Q(q,t). -/

@[expose] public section

namespace LeanSF.CoefficientField

abbrev NaturalParameterPolynomial := MvPolynomial (Fin 2) ℕ

noncomputable def naturalParameterEmbedding : NaturalParameterPolynomial →+* RationalFunction :=
  (algebraMap ParameterPolynomial RationalFunction).comp (MvPolynomial.map (Nat.castRingHom ℚ))

@[simp] theorem naturalParameterEmbedding_X (i : Fin 2) :
    naturalParameterEmbedding (MvPolynomial.X i) = parameter i := by
  simp only [naturalParameterEmbedding, RingHom.comp_apply, MvPolynomial.map_X, parameter]

theorem naturalParameterEmbedding_injective : Function.Injective naturalParameterEmbedding :=
  polynomialEmbedding_injective.comp
    (MvPolynomial.map_injective (Nat.castRingHom ℚ) (Nat.cast_injective (R := ℚ)))

end LeanSF.CoefficientField
