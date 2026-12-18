module

public import SymmetricFunctions.GradedCoordinates

/-! Weighted substitution with coefficient changes and uniform degree multiplication. -/

@[expose] public section

namespace LeanSF

theorem eval₂Hom_isWeightedHomogeneous_of_weighted {R S σ τ : Type*}
    [CommSemiring R] [CommSemiring S] {w : σ → ℕ} {v : τ → ℕ}
    {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsWeightedHomogeneous w d)
    (φ : R →+* S) (g : σ → MvPolynomial τ S)
    (hg : ∀ i, (g i).IsWeightedHomogeneous v (w i)) :
    (MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ) g f).IsWeightedHomogeneous v d := by
  induction hf using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simpa only [map_zero] using MvPolynomial.isWeightedHomogeneous_zero S v d
  | add p q hp hq ihp ihq => simpa only [map_add] using ihp.add ihq
  | monomial s r hs =>
    rw [MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply]
    have hprod : (s.prod fun i k => g i ^ k).IsWeightedHomogeneous v (Finsupp.weight w s) := by
      have h := MvPolynomial.IsWeightedHomogeneous.prod s.support (fun i => g i ^ s i)
        (fun i => s i * w i) (fun i _ => (hg i).pow (s i))
      simpa only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using h
    simpa only [hs] using hprod.C_mul (φ r)

theorem isWeightedHomogeneous_scaled_weights {R σ : Type*} [CommSemiring R]
    {w : σ → ℕ} {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsWeightedHomogeneous w d) (c : ℕ) :
    f.IsWeightedHomogeneous (fun i => c * w i) (c * d) := by
  intro s hs
  have hw : Finsupp.weight (fun i => c * w i) s = c * Finsupp.weight w s := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_left_comm _ _ _
  exact hw.trans (congrArg (c * ·) (hf hs))

namespace SymmetricFunction

theorem powerEvaluation_isHomogeneous_mul (R : Type*) [CommRing R] [Algebra ℚ R]
    (p : ℕ+ → SymmetricFunction R) (c : ℕ) (hp : ∀ n, IsHomogeneous (p n) (c * (n : ℕ)))
    {f : SymmetricFunction R} {d : ℕ} (hf : IsHomogeneous f d) :
    IsHomogeneous (powerEvaluation R p f) (c * d) := by
  apply aeval_isWeightedHomogeneous_of_weighted
    (isWeightedHomogeneous_scaled_weights (powerSumAlgEquiv_symm_isHomogeneous R hf) c)
  intro i
  exact hp ⟨i + 1, Nat.succ_pos i⟩

end SymmetricFunction
end LeanSF
