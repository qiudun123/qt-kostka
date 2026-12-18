module

public import SymmetricFunctions.Grading
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Weighted homogeneous substitution and ordinary finite-alphabet degree. -/

@[expose] public section

namespace LeanSF

theorem aeval_isHomogeneous_of_weighted {R σ τ : Type*} [CommSemiring R]
    {w : σ → ℕ} {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsWeightedHomogeneous w d) (g : σ → MvPolynomial τ R)
    (hg : ∀ i, (g i).IsHomogeneous (w i)) :
    (MvPolynomial.aeval g f).IsHomogeneous d := by
  induction hf using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simpa only [map_zero] using MvPolynomial.isHomogeneous_zero (σ := τ) (R := R) d
  | add p q hp hq ihp ihq => simpa only [map_add] using ihp.add ihq
  | monomial s r hs =>
    rw [MvPolynomial.aeval_monomial]
    have hprod : (s.prod fun i k => g i ^ k).IsHomogeneous (Finsupp.weight w s) := by
      have h := MvPolynomial.IsHomogeneous.prod s.support (fun i => g i ^ s i)
        (fun i => w i * s i) (fun i _ => (hg i).pow (s i))
      simpa only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_comm] using h
    simpa only [hs, MvPolynomial.algebraMap_eq] using hprod.C_mul r

theorem esymm_isHomogeneous (R σ : Type*) [CommSemiring R] [Fintype σ] (k : ℕ) :
    (MvPolynomial.esymm σ R k).IsHomogeneous k := by
  classical
  unfold MvPolynomial.esymm
  apply MvPolynomial.IsHomogeneous.sum
  intro s hs
  have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
  convert MvPolynomial.IsHomogeneous.prod s (fun i => MvPolynomial.X (R := R) i)
    (fun _ => 1) (fun i _ => MvPolynomial.isHomogeneous_X R i) using 1
  simpa using hcard.symm

namespace SymmetricFunction

theorem specialize_isHomogeneous (R : Type*) [CommSemiring R]
    {f : SymmetricFunction R} {d : ℕ} (hf : IsHomogeneous f d) (n : ℕ) :
    (specialize R n f).val.IsHomogeneous d := by
  rw [specialize_coe]
  exact aeval_isHomogeneous_of_weighted hf _ (fun i => esymm_isHomogeneous R (Fin n) (i + 1))

end SymmetricFunction
end LeanSF
