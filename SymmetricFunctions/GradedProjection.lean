module

public import SymmetricFunctions.WeightedSubstitution
public import SymmetricFunctions.GradedSpecialization

/-! Degree-preserving homomorphisms commute with weighted homogeneous projections. -/

@[expose] public section

namespace LeanSF

theorem weightedHomogeneousComponent_commute {R S σ τ : Type*}
    [CommSemiring R] [CommSemiring S] (w : σ → ℕ) (v : τ → ℕ)
    (φ : MvPolynomial σ R →+* MvPolynomial τ S)
    (hφ : ∀ (f : MvPolynomial σ R) (d : ℕ),
      f.IsWeightedHomogeneous w d → (φ f).IsWeightedHomogeneous v d)
    (n : ℕ) (f : MvPolynomial σ R) :
    φ (MvPolynomial.weightedHomogeneousComponent w n f) =
      MvPolynomial.weightedHomogeneousComponent v n (φ f) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial s r =>
    have hf := MvPolynomial.isWeightedHomogeneous_monomial w s r rfl
    have hg := hφ _ (Finsupp.weight w s) hf
    rw [MvPolynomial.weightedHomogeneousComponent_of_mem hf,
      MvPolynomial.weightedHomogeneousComponent_of_mem hg]
    by_cases h : n = Finsupp.weight w s <;> simp only [h, ite_true, ite_false, map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]

namespace SymmetricFunction

theorem specialize_homogeneousComponent (R : Type*) [CommSemiring R]
    (m n : ℕ) (f : SymmetricFunction R) :
    (specialize R m (homogeneousComponent R n f)).val =
      MvPolynomial.homogeneousComponent n (specialize R m f).val := by
  let φ : SymmetricFunction R →ₐ[R] MvPolynomial (Fin m) R :=
    (MvPolynomial.symmetricSubalgebra (Fin m) R).val.comp (specialize R m)
  exact weightedHomogeneousComponent_commute Nat.succ 1 φ.toRingHom
    (fun f d hf => specialize_isHomogeneous R hf m) n f

end SymmetricFunction
end LeanSF
