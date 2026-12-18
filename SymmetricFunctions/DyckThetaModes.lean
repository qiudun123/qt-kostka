module

public import SymmetricFunctions.DyckRankCommutator
public import SymmetricFunctions.DyckPolynomialSeed
public import SymmetricFunctions.ModifiedMacdonaldPiIntertwining

/-! The concrete single-part Dyck action is the existing Macdonald integer mode. -/

@[expose] public section

namespace LeanSF.CoefficientField.DyckPolynomial

open SymmetricFunction

theorem lowerTranslation_addMarked_zero :
    (lowerTranslation 0).comp (addMarked 0) =
      (Polynomial.mapAlgHom (levelCoefficientInclusion 0)).comp addMAlphabet := by
  apply power_algHom_ext
  intro k
  change lowerTranslation 0 (addMarked 0 (powerSum RationalFunction k)) = _
  rw [addMarked_powerSum, map_add, map_smul, map_pow, lowerTranslation_C, lowerTranslation_X]
  have hx : lowerVariable 0 (0 : Fin 1) = Polynomial.X := rfl
  rw [hx]
  simp only [lowerCoefficientTranslation, AlgHom.comp_apply,
    addOneMinusParameterAlphabet_powerSum, addMAlphabet_powerSum,
    map_add, map_smul, map_pow, Polynomial.coe_mapAlgHom,
    Polynomial.map_C, Polynomial.map_X, AlgHom.coe_toRingHom,
    levelCoefficientInclusion_apply, plethysticDenominator]
  change Polynomial.C (MvPolynomial.C (powerSum RationalFunction k)) +
      (1 - q ^ (k : ℕ)) • (Polynomial.X ^ (k : ℕ) : Polynomial (Level 0)) +
      ((q ^ (k : ℕ) - 1) * t ^ (k : ℕ)) • Polynomial.X ^ (k : ℕ) =
    Polynomial.C (MvPolynomial.C (powerSum RationalFunction k)) +
      ((1 - q ^ (k : ℕ)) * (1 - t ^ (k : ℕ))) • Polynomial.X ^ (k : ℕ)
  rw [add_assoc, ← add_smul]
  congr 2
  ring

theorem lower_X_pow_addMarked_zero (n : ℕ) (f : Symmetric) :
    lower 0 (MvPolynomial.X (0 : Fin 1) ^ n * addMarked 0 f) =
      MvPolynomial.C (macdonaldD n f) := by
  rw [lower_eq_contract, map_mul, map_pow, lowerTranslation_X]
  have hx : lowerVariable 0 (0 : Fin 1) = Polynomial.X := rfl
  rw [hx, mul_comm]
  have ht := DFunLike.congr_fun lowerTranslation_addMarked_zero f
  change lowerTranslation 0 (addMarked 0 f) =
    Polynomial.mapAlgHom (levelCoefficientInclusion 0) (addMAlphabet f) at ht
  rw [ht, polynomialCoefficientContract_mul_X_pow]
  have hm := polynomialCoefficientContract_map RationalFunction Symmetric (Level 0)
    (levelCoefficientInclusion 0)
    (fun r => signedElementaryInt RationalFunction ((n : ℤ) + r)) (addMAlphabet f)
  change MvPolynomial.C (macdonaldD n f) =
    polynomialCoefficientContract RationalFunction (Level 0)
      (fun r => MvPolynomial.C (signedElementaryInt RationalFunction ((n : ℤ) + r)))
      (Polynomial.mapAlgHom (levelCoefficientInclusion 0) (addMAlphabet f)) at hm
  have hc : (fun r : ℕ => (MvPolynomial.C (signedElementaryInt RationalFunction ((r + n : ℕ) : ℤ)) : Level 0)) =
      (fun r : ℕ => (MvPolynomial.C (signedElementaryInt RationalFunction ((n : ℤ) + r)) : Level 0)) := by
    funext r
    congr 2
    omega
  rw [hc]
  exact hm.symm

theorem lowerAll_one_X_pow_raiseStar (n : ℕ) (f : Symmetric) :
    lowerAll 1 (MvPolynomial.X (0 : Fin 1) ^ n * raiseStar 0 (MvPolynomial.C f)) =
      macdonaldD n f := by
  change lowerAll 0 (lower 0 (MvPolynomial.X (0 : Fin 1) ^ n * raiseStar 0 (MvPolynomial.C f))) = _
  rw [raiseStar_C, lower_X_pow_addMarked_zero]
  change (MvPolynomial.C (macdonaldD n f) : Level 0).coeff 0 = _
  simp

theorem lowerAll_one_signed_X_pow_raiseStar (n : ℕ) (f : Symmetric) :
    lowerAll 1 ((-1 : RationalFunction) ^ n •
      (MvPolynomial.X (0 : Fin 1) ^ n * raiseStar 0 (MvPolynomial.C f))) =
        (-1 : RationalFunction) ^ n • macdonaldD n f := by
  rw [map_smul, lowerAll_one_X_pow_raiseStar]

end LeanSF.CoefficientField.DyckPolynomial

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem scaled_thetaElementary_one_all (f : Symmetric) :
    M • thetaElementary 1 f = elementary RationalFunction 1 * f + macdonaldD 1 f := by
  let L : Module.End RationalFunction Symmetric :=
    M • thetaElementary 1 - LinearMap.mulLeft RationalFunction (elementary RationalFunction 1)
      - macdonaldD 1
  have h1 : L 1 = 0 := by
    have hd : macdonaldD 1 1 = -elementary RationalFunction 1 := by
      simpa only [Nat.cast_one, pow_one, neg_smul, one_smul] using macdonaldD_one_nat 1
    simp [L, thetaElementary_one_input, hd]
  have hC (r : RationalFunction) : L (MvPolynomial.C r) = 0 := by
    have hCr : (MvPolynomial.C r : Symmetric) = r • (1 : Symmetric) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [hCr, map_smul, h1, smul_zero]
  have hp : zeroAlphabet RationalFunction (f - MvPolynomial.C (zeroAlphabet RationalFunction f)) = 0 := by
    simp
  have hL : L (f - MvPolynomial.C (zeroAlphabet RationalFunction f)) = 0 := by
    change M • thetaElementary 1 (f - MvPolynomial.C (zeroAlphabet RationalFunction f)) -
      elementary RationalFunction 1 * (f - MvPolynomial.C (zeroAlphabet RationalFunction f)) -
        macdonaldD 1 (f - MvPolynomial.C (zeroAlphabet RationalFunction f)) = 0
    rw [scaled_thetaElementary_one _ hp]
    abel
  have hf : L f = 0 := by
    have hsplit : f = (f - MvPolynomial.C (zeroAlphabet RationalFunction f)) +
        MvPolynomial.C (zeroAlphabet RationalFunction f) := (sub_add_cancel _ _).symm
    rw [hsplit, map_add, hL, hC, add_zero]
  change M • thetaElementary 1 f - elementary RationalFunction 1 * f - macdonaldD 1 f = 0 at hf
  have he := sub_eq_zero.mp hf
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

theorem theta_e1_add_D1 (f g : Symmetric) :
    theta f (elementary RationalFunction 1 * g + macdonaldD 1 g) =
      elementary RationalFunction 1 * theta f g + macdonaldD 1 (theta f g) := by
  rw [← scaled_thetaElementary_one_all g, map_smul,
    ← scaled_thetaElementary_one_all (theta f g)]
  congr 1
  change theta f (theta (elementary RationalFunction 1) g) =
    theta (elementary RationalFunction 1) (theta f g)
  rw [theta_comp, theta_comp, mul_comm]

theorem theta_e1_D1_commutator (f g : Symmetric) :
    theta f (elementary RationalFunction 1 * g) - elementary RationalFunction 1 * theta f g =
      macdonaldD 1 (theta f g) - theta f (macdonaldD 1 g) := by
  have h := theta_e1_add_D1 f g
  rw [map_add] at h
  apply MvPolynomial.ext
  intro d
  have hd := congrArg (fun P : Symmetric => P.coeff d) h
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub] at hd ⊢
  linear_combination hd

theorem diagramT_oneBox {D E : YoungDiagram} {c : ℕ × ℕ}
    (hc : c ∉ D.cells) (hE : E.cells = insert c D.cells) :
    diagramT E = cellParameterWeight c * diagramT D := by
  simp only [diagramT, hE, Finset.prod_insert hc]

theorem partitionT_oneBox {n : ℕ} (μ : Nat.Partition n) (ν : Nat.Partition (n + 1))
    (hμν : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν) :
    partitionT ν = (partitionB ν - partitionB μ) * partitionT μ := by
  obtain ⟨c, hc, hν⟩ := diagram_oneBox_exists hμν
    (by simp only [YoungDiagram.card_ofPartition])
  have hB := diagramB_oneBox hc hν
  have hT := diagramT_oneBox hc hν
  change diagramT _ = (diagramB _ - diagramB _) * diagramT _
  rw [hT, hB, add_sub_cancel_left]

theorem nabla_modifiedMacdonald_repr (f : Symmetric) (ν : Σ n, Nat.Partition n) :
    modifiedMacdonaldGlobalBasis.repr (nabla f) ν =
      partitionT ν.2 * modifiedMacdonaldGlobalBasis.repr f ν := by
  change modifiedMacdonaldGlobalBasis.repr (nabla.toLinearMap f) ν = _
  rw [nabla_eq_spectral, modifiedMacdonaldSpectral_repr]

theorem nabla_elementary_one_modifiedMacdonald {n : ℕ} (μ : Nat.Partition n) :
    nabla (elementary RationalFunction 1 * modifiedMacdonald μ) =
      -macdonaldD 1 (nabla (modifiedMacdonald μ)) := by
  classical
  apply sub_eq_zero.mp
  apply modifiedMacdonaldGlobalBasis.repr.injective
  ext ν
  simp only [map_sub, map_neg, Finsupp.sub_apply, Finsupp.neg_apply, map_zero, Finsupp.zero_apply,
    nabla_modifiedMacdonald_repr, nabla_modifiedMacdonald, map_smul, Finsupp.smul_apply,
    smul_eq_mul, macdonaldD_one_modifiedMacdonald_repr]
  by_cases hd : ν.1 = n + 1
  · rcases ν with ⟨d, ν⟩
    dsimp only at hd
    subst d
    by_cases hc : modifiedMacdonaldGlobalBasis.repr
        (elementary RationalFunction 1 * modifiedMacdonald μ) ⟨n + 1, ν⟩ = 0
    · rw [hc]
      ring
    · rw [partitionT_oneBox μ ν (modifiedMacdonald_elementary_one_support n μ ν hc)]
      ring
  · have hz := modifiedMacdonaldGlobalBasis_repr_homogeneous_of_ne (n + 1)
      (homogeneousElementaryOneMultiply n (modifiedMacdonaldBasis n μ)) ν hd
    rw [homogeneousElementaryOneMultiply_coe] at hz
    change modifiedMacdonaldGlobalBasis.repr
      (elementary RationalFunction 1 * modifiedMacdonald μ) ν = 0 at hz
    rw [hz]
    ring

theorem nabla_elementary_one_intertwining (f : Symmetric) :
    nabla (elementary RationalFunction 1 * f) = -macdonaldD 1 (nabla f) := by
  have h : nabla.toLinearMap.comp (LinearMap.mulLeft RationalFunction (elementary RationalFunction 1)) =
      -(macdonaldD 1).comp nabla.toLinearMap := by
    apply modifiedMacdonaldGlobalBasis.ext
    rintro ⟨n, μ⟩
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.mulLeft_apply,
      modifiedMacdonaldGlobalBasis_apply]
    exact nabla_elementary_one_modifiedMacdonald μ
  exact DFunLike.congr_fun h f

theorem macdonaldD_one_eq_nabla_conjugate (f : Symmetric) :
    macdonaldD 1 f = -nabla (elementary RationalFunction 1 * nabla.symm f) := by
  rw [nabla_elementary_one_intertwining, LinearEquiv.apply_symm_apply, neg_neg]

end LeanSF.CoefficientField
