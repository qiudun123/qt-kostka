module

public import SymmetricFunctions.PowerScale

/-! Grading compatibility of power-sum coordinates and diagonal substitutions. -/

@[expose] public section

namespace LeanSF

theorem aeval_isWeightedHomogeneous_of_weighted {R σ τ : Type*} [CommSemiring R]
    {w : σ → ℕ} {v : τ → ℕ} {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsWeightedHomogeneous w d) (g : σ → MvPolynomial τ R)
    (hg : ∀ i, (g i).IsWeightedHomogeneous v (w i)) :
    (MvPolynomial.aeval g f).IsWeightedHomogeneous v d := by
  induction hf using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simpa only [map_zero] using MvPolynomial.isWeightedHomogeneous_zero R v d
  | add p q hp hq ihp ihq => simpa only [map_add] using ihp.add ihq
  | monomial s r hs =>
    rw [MvPolynomial.aeval_monomial]
    have hprod : (s.prod fun i k => g i ^ k).IsWeightedHomogeneous v (Finsupp.weight w s) := by
      have h := MvPolynomial.IsWeightedHomogeneous.prod s.support (fun i => g i ^ s i)
        (fun i => s i * w i) (fun i _ => (hg i).pow (s i))
      simpa only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using h
    simpa only [hs, MvPolynomial.algebraMap_eq] using hprod.C_mul r

theorem rename_isWeightedHomogeneous_of_weighted {R σ τ : Type*} [CommSemiring R]
    {w : σ → ℕ} {v : τ → ℕ} {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsWeightedHomogeneous w d) (r : σ → τ) (hr : ∀ i, v (r i) = w i) :
    (MvPolynomial.rename r f).IsWeightedHomogeneous v d := by
  have heq : MvPolynomial.rename r = MvPolynomial.aeval (fun i => MvPolynomial.X (r i) : σ → MvPolynomial τ R) := by
    ext i : 1
    simp only [MvPolynomial.rename_X, MvPolynomial.aeval_X]
  rw [heq]
  apply aeval_isWeightedHomogeneous_of_weighted hf (fun i => MvPolynomial.X (r i))
  intro i
  simpa only [hr] using MvPolynomial.isWeightedHomogeneous_X R v (r i)

namespace SymmetricFunction

theorem powerSubstitution_isHomogeneous (R : Type*) [CommRing R]
    {f : SymmetricFunction R} {d : ℕ} (hf : IsHomogeneous f d) :
    IsHomogeneous (powerSubstitution R f) d := by
  exact aeval_isWeightedHomogeneous_of_weighted hf _ (fun i => powerSumAux_isHomogeneous R (i + 1))

theorem elementaryInPowerCoordinates_isHomogeneous (R : Type*) [CommRing R] [Algebra ℚ R]
    (k : ℕ) : IsHomogeneous (elementaryInPowerCoordinates R k) k := by
  change MvPolynomial.IsWeightedHomogeneous Nat.succ (elementaryInPowerCoordinates R k) k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      rw [elementaryInPowerCoordinates_zero]
      exact MvPolynomial.isWeightedHomogeneous_one R Nat.succ
    · have hpos := Nat.pos_of_ne_zero hk
      rw [elementaryInPowerCoordinates_pos R hpos]
      unfold inverseNewtonCoefficient
      apply MvPolynomial.IsWeightedHomogeneous.C_mul
      apply MvPolynomial.IsWeightedHomogeneous.add
      · have hx : Nat.succ (k - 1) = k := by omega
        simpa only [hx] using MvPolynomial.isWeightedHomogeneous_X R Nat.succ (k - 1)
      · apply MvPolynomial.IsWeightedHomogeneous.sum
        intro a _
        have ha := Finset.mem_filter.mp a.property
        have hs := Finset.mem_antidiagonal.mp ha.1
        have hx : Nat.succ (a.val.2 - 1) = a.val.2 := by
          have hp := powerSumTerms_snd_pos k a
          omega
        have hX : (MvPolynomial.X (a.val.2 - 1) : SymmetricFunction R).IsWeightedHomogeneous
            Nat.succ a.val.2 := by
          simpa only [hx] using MvPolynomial.isWeightedHomogeneous_X R Nat.succ (a.val.2 - 1)
        have hc : ((-1 : SymmetricFunction R) ^ a.val.1).IsWeightedHomogeneous Nat.succ 0 := by
          simpa only [map_pow, map_neg, map_one] using
            MvPolynomial.isWeightedHomogeneous_C Nat.succ ((-1 : R) ^ a.val.1)
        have ht := ((hc.mul (ih a.val.1 (powerSumTerms_fst_lt k a))).mul hX)
        simpa only [zero_add, hs] using ht

theorem inversePowerSubstitution_isHomogeneous (R : Type*) [CommRing R] [Algebra ℚ R]
    {f : SymmetricFunction R} {d : ℕ} (hf : IsHomogeneous f d) :
    IsHomogeneous (inversePowerSubstitution R f) d := by
  exact aeval_isWeightedHomogeneous_of_weighted hf _
    (fun i => elementaryInPowerCoordinates_isHomogeneous R (i + 1))

theorem powerSumAlgEquiv_isHomogeneous (R : Type*) [CommRing R] [Algebra ℚ R]
    {f : MvPolynomial ℕ R} {d : ℕ} (hf : f.IsWeightedHomogeneous Nat.succ d) :
    IsHomogeneous (powerSumAlgEquiv R f) d := by
  change IsHomogeneous (powerSubstitution R f) d
  exact powerSubstitution_isHomogeneous R hf

theorem powerSumAlgEquiv_symm_isHomogeneous (R : Type*) [CommRing R] [Algebra ℚ R]
    {f : SymmetricFunction R} {d : ℕ} (hf : IsHomogeneous f d) :
    ((powerSumAlgEquiv R).symm f).IsWeightedHomogeneous Nat.succ d := by
  change IsHomogeneous (inversePowerSubstitution R f) d
  exact inversePowerSubstitution_isHomogeneous R hf

theorem positivePowerSumAlgEquiv_isHomogeneous (R : Type*) [CommRing R] [Algebra ℚ R]
    {f : MvPolynomial ℕ+ R} {d : ℕ} (hf : f.IsWeightedHomogeneous (fun k : ℕ+ => (k : ℕ)) d) :
    IsHomogeneous (positivePowerSumAlgEquiv R f) d := by
  apply powerSumAlgEquiv_isHomogeneous R
  apply rename_isWeightedHomogeneous_of_weighted hf Equiv.pnatEquivNat
  intro k
  exact k.natPred_add_one

theorem positivePowerSumAlgEquiv_symm_isHomogeneous (R : Type*) [CommRing R] [Algebra ℚ R]
    {f : SymmetricFunction R} {d : ℕ} (hf : IsHomogeneous f d) :
    ((positivePowerSumAlgEquiv R).symm f).IsWeightedHomogeneous (fun k : ℕ+ => (k : ℕ)) d := by
  apply rename_isWeightedHomogeneous_of_weighted (powerSumAlgEquiv_symm_isHomogeneous R hf)
    Equiv.pnatEquivNat.symm
  intro i
  rfl

theorem powerEvaluation_isHomogeneous (R : Type*) [CommRing R] [Algebra ℚ R]
    (p : ℕ+ → SymmetricFunction R) (hp : ∀ k, IsHomogeneous (p k) k)
    {f : SymmetricFunction R} {d : ℕ} (hf : IsHomogeneous f d) :
    IsHomogeneous (powerEvaluation R p f) d := by
  apply aeval_isWeightedHomogeneous_of_weighted (powerSumAlgEquiv_symm_isHomogeneous R hf)
  intro i
  exact hp ⟨i + 1, Nat.succ_pos i⟩

theorem powerScale_isHomogeneous (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → R) {f : SymmetricFunction R} {d : ℕ} (hf : IsHomogeneous f d) :
    IsHomogeneous (powerScale R a f) d := by
  apply powerEvaluation_isHomogeneous R _ _ hf
  intro k
  change MvPolynomial.IsWeightedHomogeneous Nat.succ (a k • powerSum R k) k
  simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq] using
    MvPolynomial.IsWeightedHomogeneous.C_mul (powerSum_isHomogeneous R k) (a k)

theorem powerScaleEquiv_isHomogeneous (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) {f : SymmetricFunction R} {d : ℕ} (hf : IsHomogeneous f d) :
    IsHomogeneous (powerScaleEquiv R a f) d := by
  change IsHomogeneous (powerScale R (fun k => (a k : R)) f) d
  exact powerScale_isHomogeneous R _ hf

theorem powerScaleEquiv_symm_isHomogeneous (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) {f : SymmetricFunction R} {d : ℕ} (hf : IsHomogeneous f d) :
    IsHomogeneous ((powerScaleEquiv R a).symm f) d := by
  change IsHomogeneous (powerScale R (fun k => (((a k)⁻¹ : Rˣ) : R)) f) d
  exact powerScale_isHomogeneous R _ hf

theorem isHomogeneous_powerScaleEquiv_iff (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (f : SymmetricFunction R) (d : ℕ) :
    IsHomogeneous (powerScaleEquiv R a f) d ↔ IsHomogeneous f d := by
  constructor
  · intro hf
    simpa only [AlgEquiv.symm_apply_apply] using powerScaleEquiv_symm_isHomogeneous R a hf
  · exact powerScaleEquiv_isHomogeneous R a

end SymmetricFunction
end LeanSF
