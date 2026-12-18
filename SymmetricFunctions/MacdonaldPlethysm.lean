module

public import SymmetricFunctions.OmegaHall
public import SymmetricFunctions.GradedPlethysticAlphabet
public import SymmetricFunctions.PlethysticCompatibility

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## MacdonaldForms -/

section

/-! Full concrete Macdonald and star forms and their actual Hall substitution bridges. -/

@[expose] public section

namespace LeanSF

theorem multiset_prod_const_pow {α R : Type*} [CommMonoid R]
    (s : Multiset α) (c : R) (f : α → ℕ) :
    (s.map (fun i => c ^ f i)).prod = c ^ (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, pow_add]

theorem partition_sum_sub_one {n : ℕ} (μ : Nat.Partition n) :
    (μ.parts.map (fun i => i - 1)).sum = n - μ.parts.card := by
  rw [Multiset.sum_map_tsub μ.parts (fun i hi => μ.parts_pos hi)]
  simp [μ.parts_sum]

namespace CoefficientField

open SymmetricFunction

noncomputable def macdonaldFactor (k : ℕ) : RationalFunction :=
  (1 - q ^ k) / (1 - t ^ k)

noncomputable def starFactor (k : ℕ) : RationalFunction :=
  (-1) ^ (k - 1) * (1 - q ^ k) * (1 - t ^ k)

noncomputable def macdonaldScaleUnit (k : ℕ+) : RationalFunctionˣ :=
  Units.mk0 (macdonaldFactor k)
    (div_ne_zero (one_sub_parameter_pow_ne_zero 0 k k.property)
      (one_sub_parameter_pow_ne_zero 1 k k.property))

noncomputable def starScaleUnit (k : ℕ+) : RationalFunctionˣ :=
  Units.mk0 (starFactor k)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (one_sub_parameter_pow_ne_zero 0 k k.property))
      (one_sub_parameter_pow_ne_zero 1 k k.property))

noncomputable def macdonaldScale : Symmetric ≃ₐ[RationalFunction] Symmetric :=
  powerScaleEquiv RationalFunction macdonaldScaleUnit

noncomputable def starScale : Symmetric ≃ₐ[RationalFunction] Symmetric :=
  powerScaleEquiv RationalFunction starScaleUnit

@[simp] theorem macdonaldScale_powerSum (k : ℕ+) :
    macdonaldScale (powerSum RationalFunction k) = macdonaldFactor k • powerSum RationalFunction k :=
  powerScaleEquiv_powerSum RationalFunction macdonaldScaleUnit k

@[simp] theorem starScale_powerSum (k : ℕ+) :
    starScale (powerSum RationalFunction k) = starFactor k • powerSum RationalFunction k :=
  powerScaleEquiv_powerSum RationalFunction starScaleUnit k

theorem macdonaldScale_powerProduct {n : ℕ} (μ : Nat.Partition n) :
    macdonaldScale (powerProduct RationalFunction μ) =
      (μ.parts.map macdonaldFactor).prod • powerProduct RationalFunction μ :=
  powerScaleEquiv_powerProduct_of_nat RationalFunction macdonaldScaleUnit macdonaldFactor
    (fun _ => rfl) μ

theorem starFactor_product {n : ℕ} (μ : Nat.Partition n) :
    (μ.parts.map starFactor).prod = (-1 : RationalFunction) ^ (n - μ.parts.card) *
      (μ.parts.map (fun i => (1 - q ^ i) * (1 - t ^ i))).prod := by
  have he : starFactor =
      (fun i => (-1 : RationalFunction) ^ (i - 1) * ((1 - q ^ i) * (1 - t ^ i))) := by
    funext i
    exact mul_assoc _ _ _
  rw [he, Multiset.prod_map_mul, multiset_prod_const_pow, partition_sum_sub_one]

theorem starScale_powerProduct {n : ℕ} (μ : Nat.Partition n) :
    starScale (powerProduct RationalFunction μ) =
      ((-1 : RationalFunction) ^ (n - μ.parts.card) *
        (μ.parts.map (fun i => (1 - q ^ i) * (1 - t ^ i))).prod) •
          powerProduct RationalFunction μ := by
  change powerScaleEquiv RationalFunction starScaleUnit (powerProduct RationalFunction μ) = _
  rw [powerScaleEquiv_powerProduct_of_nat RationalFunction starScaleUnit starFactor
    (fun _ => rfl), starFactor_product]

theorem starScale_eq_omega_multiplyM (f : Symmetric) :
    starScale f = omega RationalFunction (multiplyM f) := by
  have he : starScale.toAlgHom = (omega RationalFunction).toAlgHom.comp multiplyM.toAlgHom := by
    apply power_algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, starScale_powerSum,
      multiplyM_powerSum, map_smul, omega_powerSum, smul_smul]
    congr 1
    unfold starFactor plethysticDenominator
    ring
  exact DFunLike.congr_fun he f

noncomputable def macdonaldForm : LinearMap.BilinForm RationalFunction Symmetric :=
  (hallForm RationalFunction).compl₁₂ macdonaldScale.toLinearEquiv.toLinearMap LinearMap.id

noncomputable def starForm : LinearMap.BilinForm RationalFunction Symmetric :=
  (hallForm RationalFunction).compl₁₂ starScale.toLinearEquiv.toLinearMap LinearMap.id

theorem macdonaldForm_apply (f g : Symmetric) :
    macdonaldForm f g = hallForm RationalFunction (macdonaldScale f) g := rfl

theorem starForm_apply (f g : Symmetric) :
    starForm f g = hallForm RationalFunction (starScale f) g := rfl

theorem macdonaldForm_isSymm : macdonaldForm.IsSymm := by
  constructor
  intro f g
  change hallForm RationalFunction (macdonaldScale f) g =
    hallForm RationalFunction (macdonaldScale g) f
  exact (hallForm_powerScaleEquiv_adjoint RationalFunction macdonaldScaleUnit f g).trans
    ((hallForm_isSymm RationalFunction).eq f (macdonaldScale g))

theorem starForm_isSymm : starForm.IsSymm := by
  constructor
  intro f g
  change hallForm RationalFunction (starScale f) g = hallForm RationalFunction (starScale g) f
  exact (hallForm_powerScaleEquiv_adjoint RationalFunction starScaleUnit f g).trans
    ((hallForm_isSymm RationalFunction).eq f (starScale g))

theorem macdonaldForm_nondegenerate : macdonaldForm.Nondegenerate :=
  bilinForm_compl_left_nondegenerate (hallForm RationalFunction)
    (hallForm_nondegenerate RationalFunction) macdonaldScale.toLinearEquiv

theorem starForm_nondegenerate : starForm.Nondegenerate :=
  bilinForm_compl_left_nondegenerate (hallForm RationalFunction)
    (hallForm_nondegenerate RationalFunction) starScale.toLinearEquiv

theorem starForm_eq_hallForm_omega_M (f g : Symmetric) :
    starForm f g = hallForm RationalFunction (omega RationalFunction (multiplyM f)) g := by
  rw [starForm_apply, starScale_eq_omega_multiplyM]

theorem starForm_eq_hallForm_M_omega (f g : Symmetric) :
    starForm f g = hallForm RationalFunction (multiplyM f) (omega RationalFunction g) := by
  rw [starForm_eq_hallForm_omega_M, hallForm_omega_adjoint]

theorem hallForm_powerProduct {n : ℕ} (μ ν : Nat.Partition n) :
    hallForm RationalFunction (powerProduct RationalFunction μ) (powerProduct RationalFunction ν) =
      if μ = ν then hallNorm μ else 0 := by
  rw [← powerBasis_eq_product RationalFunction n μ, ← powerBasis_eq_product RationalFunction n ν,
    hallForm_homogeneous, hallPairing_powerBasis]

theorem macdonaldForm_powerProduct {n : ℕ} (μ ν : Nat.Partition n) :
    macdonaldForm (powerProduct RationalFunction μ) (powerProduct RationalFunction ν) =
      if μ = ν then macdonaldNorm μ else 0 := by
  rw [macdonaldForm_apply, macdonaldScale_powerProduct, map_smul, LinearMap.smul_apply,
    hallForm_powerProduct]
  by_cases h : μ = ν
  · subst ν
    simp only [ite_true, smul_eq_mul]
    change (μ.parts.map (fun i => (1 - q ^ i) / (1 - t ^ i))).prod * hallNorm μ =
      hallNorm μ * (μ.parts.map (fun i => (1 - q ^ i) / (1 - t ^ i))).prod
    exact mul_comm _ _
  · simp only [ite_eq_right h, smul_zero]

theorem starForm_powerProduct {n : ℕ} (μ ν : Nat.Partition n) :
    starForm (powerProduct RationalFunction μ) (powerProduct RationalFunction ν) =
      if μ = ν then starNorm μ else 0 := by
  rw [starForm_apply, starScale_powerProduct, map_smul, LinearMap.smul_apply, hallForm_powerProduct]
  by_cases h : μ = ν
  · subst ν
    simp only [ite_true, smul_eq_mul, starNorm]
    ring
  · simp only [ite_eq_right h, smul_zero]

theorem macdonaldForm_restrict (n : ℕ) :
    macdonaldForm.compl₁₂ (homogeneousSubmodule RationalFunction n).subtype
      (homogeneousSubmodule RationalFunction n).subtype = macdonaldPairing n := by
  classical
  apply (powerBasis RationalFunction n).ext
  intro μ
  apply (powerBasis RationalFunction n).ext
  intro ν
  change macdonaldForm (powerBasis RationalFunction n μ).val (powerBasis RationalFunction n ν).val = _
  rw [powerBasis_eq_product, powerBasis_eq_product, macdonaldForm_powerProduct,
    macdonaldPairing_powerBasis]

theorem starForm_restrict (n : ℕ) :
    starForm.compl₁₂ (homogeneousSubmodule RationalFunction n).subtype
      (homogeneousSubmodule RationalFunction n).subtype = starPairing n := by
  classical
  apply (powerBasis RationalFunction n).ext
  intro μ
  apply (powerBasis RationalFunction n).ext
  intro ν
  change starForm (powerBasis RationalFunction n μ).val (powerBasis RationalFunction n ν).val = _
  rw [powerBasis_eq_product, powerBasis_eq_product, starForm_powerProduct, starPairing_powerBasis]

end CoefficientField
end LeanSF

end

/-! ## MacdonaldPlethysm -/

section

/-! Concrete plethystic and graded semantics for the full Macdonald/star forms. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem adams_macdonaldFactor_one (k : ℕ+) :
    adams k (macdonaldFactor 1) = macdonaldFactor k := by
  simp only [macdonaldFactor, pow_one, map_div₀, map_sub, map_one, adams_q, adams_t]

theorem plethysmRight_macdonaldScale :
    plethysmRight (macdonaldFactor 1 • powerSum RationalFunction 1) = macdonaldScale.toAlgHom := by
  rw [plethysmRight_scalar_powerSum_one]
  apply power_algHom_ext
  intro k
  change powerScale RationalFunction (fun n => adams n (macdonaldFactor 1))
    (powerSum RationalFunction k) = macdonaldScale (powerSum RationalFunction k)
  rw [powerScale_powerSum, adams_macdonaldFactor_one, macdonaldScale_powerSum]

theorem plethysm_macdonaldScale (f : Symmetric) :
    plethysm f (macdonaldFactor 1 • powerSum RationalFunction 1) = macdonaldScale f :=
  DFunLike.congr_fun plethysmRight_macdonaldScale f

theorem macdonaldForm_eq_hallForm_plethysm (f g : Symmetric) :
    macdonaldForm f g = hallForm RationalFunction
      (plethysm f (macdonaldFactor 1 • powerSum RationalFunction 1)) g := by
  rw [plethysm_macdonaldScale, macdonaldForm_apply]

theorem starForm_eq_hallForm_plethysm_omega (f g : Symmetric) :
    starForm f g = hallForm RationalFunction (plethysm f (M • powerSum RationalFunction 1))
      (omega RationalFunction g) := by
  rw [plethysm_M, starForm_eq_hallForm_M_omega]

theorem macdonaldScale_isHomogeneous {f : Symmetric} {d : ℕ} (hf : IsHomogeneous f d) :
    IsHomogeneous (macdonaldScale f) d :=
  powerScaleEquiv_isHomogeneous RationalFunction macdonaldScaleUnit hf

theorem starScale_isHomogeneous {f : Symmetric} {d : ℕ} (hf : IsHomogeneous f d) :
    IsHomogeneous (starScale f) d :=
  powerScaleEquiv_isHomogeneous RationalFunction starScaleUnit hf

theorem macdonaldForm_homogeneous (n : ℕ)
    (f g : homogeneousSubmodule RationalFunction n) :
    macdonaldForm f.val g.val = macdonaldPairing n f g :=
  LinearMap.congr_fun (LinearMap.congr_fun (macdonaldForm_restrict n) f) g

theorem starForm_homogeneous (n : ℕ)
    (f g : homogeneousSubmodule RationalFunction n) :
    starForm f.val g.val = starPairing n f g :=
  LinearMap.congr_fun (LinearMap.congr_fun (starForm_restrict n) f) g

theorem macdonaldForm_homogeneous_orthogonal {m n : ℕ} (hmn : m ≠ n)
    (f : homogeneousSubmodule RationalFunction m) (g : homogeneousSubmodule RationalFunction n) :
    macdonaldForm f.val g.val = 0 :=
  hallForm_homogeneous_orthogonal RationalFunction hmn
    ⟨macdonaldScale f.val, macdonaldScale_isHomogeneous f.property⟩ g

theorem starForm_homogeneous_orthogonal {m n : ℕ} (hmn : m ≠ n)
    (f : homogeneousSubmodule RationalFunction m) (g : homogeneousSubmodule RationalFunction n) :
    starForm f.val g.val = 0 :=
  hallForm_homogeneous_orthogonal RationalFunction hmn
    ⟨starScale f.val, starScale_isHomogeneous f.property⟩ g

end LeanSF.CoefficientField

end

