module

public import SymmetricFunctions.GlobalHall
public import SymmetricFunctions.PowerScale

/-! Actual diagonal power substitutions are self-adjoint for the full Hall form. -/

@[expose] public section

open Module

namespace LeanSF

theorem bilinForm_selfAdjoint_of_diagonal_basis
    {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]
    (B : LinearMap.BilinForm R M) (b : Basis ι R M) (w c : ι → R)
    (hB : ∀ i j, B (b i) (b j) = if i = j then w i else 0)
    (T : M →ₗ[R] M) (hT : ∀ i, T (b i) = c i • b i) (f g : M) :
    B (T f) g = B f (T g) := by
  have heq : B.compl₁₂ T LinearMap.id = B.compl₁₂ LinearMap.id T := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    simp only [LinearMap.compl₁₂_apply, LinearMap.id_apply]
    rw [hT, hT]
    simp only [map_smul, LinearMap.smul_apply, hB, smul_eq_mul]
    by_cases hij : i = j
    · subst j
      rfl
    · simp only [ite_eq_right hij, mul_zero]
  exact LinearMap.congr_fun (LinearMap.congr_fun heq f) g

theorem bilinForm_compl_left_nondegenerate
    {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (B : LinearMap.BilinForm R M) (hB : B.Nondegenerate) (E : M ≃ₗ[R] M) :
    (B.compl₁₂ E.toLinearMap LinearMap.id).Nondegenerate := by
  constructor
  · intro f hf
    apply E.injective
    rw [map_zero]
    exact hB.1 (E f) hf
  · intro g hg
    apply hB.2 g
    intro f
    have h := hg (E.symm f)
    simpa only [LinearMap.compl₁₂_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using h

namespace SymmetricFunction

noncomputable def powerScaleIndexWeight {R : Type*} [CommRing R]
    (a : ℕ+ → R) : ℕ → R
  | 0 => 1
  | i + 1 => a ⟨i + 1, Nat.zero_lt_succ i⟩

theorem powerScale_powerSumAux_succ (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → R) (i : ℕ) :
    powerScale R a (powerSumAux R (i + 1)) =
      a ⟨i + 1, Nat.zero_lt_succ i⟩ • powerSumAux R (i + 1) :=
  powerScale_powerSum R a ⟨i + 1, Nat.zero_lt_succ i⟩

theorem powerScale_powerSumAux (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → R) (i : ℕ) :
    powerScale R a (powerSumAux R i) = powerScaleIndexWeight a i • powerSumAux R i := by
  cases i with
  | zero =>
    have hz : powerSumAux R 0 = 0 := by simp [powerSumAux]
    rw [hz, map_zero, smul_zero]
  | succ i => exact powerScale_powerSumAux_succ R a i

theorem powerScale_powerProduct (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → R) {n : ℕ} (μ : Nat.Partition n) :
    powerScale R a (powerProduct R μ) =
      (μ.parts.map (powerScaleIndexWeight a)).prod • powerProduct R μ := by
  unfold powerProduct
  rw [map_multiset_prod, Multiset.map_map]
  simp only [Function.comp_apply, powerScale_powerSumAux, Algebra.smul_def, Multiset.prod_map_mul]
  rw [map_multiset_prod, Multiset.map_map]
  rfl

theorem powerScale_powerProduct_of_nat (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → R) (b : ℕ → R) (hab : ∀ k : ℕ+, a k = b k)
    {n : ℕ} (μ : Nat.Partition n) :
    powerScale R a (powerProduct R μ) = (μ.parts.map b).prod • powerProduct R μ := by
  rw [powerScale_powerProduct]
  congr 1
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro i hi
  cases i with
  | zero => have hp := μ.parts_pos hi; omega
  | succ i => exact hab ⟨i + 1, Nat.zero_lt_succ i⟩

theorem powerScaleEquiv_powerProduct_of_nat (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (b : ℕ → R) (hab : ∀ k : ℕ+, (a k : R) = b k)
    {n : ℕ} (μ : Nat.Partition n) :
    powerScaleEquiv R a (powerProduct R μ) = (μ.parts.map b).prod • powerProduct R μ :=
  powerScale_powerProduct_of_nat R (fun k => (a k : R)) b hab μ

noncomputable def powerScaleMonomialWeight {R : Type*} [CommRing R]
    (a : ℕ+ → R) (s : ℕ →₀ ℕ) : R :=
  s.prod (fun i m => a ⟨i + 1, Nat.zero_lt_succ i⟩ ^ m)

theorem powerScale_powerMonomialBasis (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → R) (s : ℕ →₀ ℕ) :
    powerScale R a (powerMonomialBasis R s) =
      powerScaleMonomialWeight a s • powerMonomialBasis R s := by
  classical
  simp only [powerMonomialBasis_apply, MvPolynomial.monomial_eq,
    one_mul, map_one, Finsupp.prod, map_prod, map_pow, powerSumAlgEquiv_X,
    powerScale_powerSumAux_succ, smul_pow, Finset.prod_smul, powerScaleMonomialWeight]

theorem hallForm_powerScale_adjoint (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → R) (f g : SymmetricFunction R) :
    hallForm R (powerScale R a f) g = hallForm R f (powerScale R a g) := by
  classical
  exact bilinForm_selfAdjoint_of_diagonal_basis (hallForm R) (powerMonomialBasis R)
    (fun s => (powerExponentZ s : R)) (powerScaleMonomialWeight a)
    (hallForm_powerMonomialBasis R) (powerScale R a).toLinearMap
    (powerScale_powerMonomialBasis R a) f g

theorem hallForm_powerScaleEquiv_adjoint (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (f g : SymmetricFunction R) :
    hallForm R (powerScaleEquiv R a f) g = hallForm R f (powerScaleEquiv R a g) :=
  hallForm_powerScale_adjoint R (fun k => (a k : R)) f g

end SymmetricFunction
end LeanSF
