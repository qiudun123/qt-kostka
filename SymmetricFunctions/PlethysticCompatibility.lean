module

public import SymmetricFunctions.Plethysm
public import SymmetricFunctions.GradedPlethysticAlphabet

/-! General plethysm agrees with the proved special alphabet automorphisms. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction (plethysm plethysmRight powerSum)

theorem plethysmRight_M : plethysmRight (M • powerSum RationalFunction 1) = multiplyM.toAlgHom := by
  rw [SymmetricFunction.plethysmRight_scalar_powerSum_one]
  apply SymmetricFunction.power_algHom_ext
  intro k
  change SymmetricFunction.powerScale RationalFunction (fun n => adams n M) (powerSum RationalFunction k) =
    multiplyM (powerSum RationalFunction k)
  rw [SymmetricFunction.powerScale_powerSum, adams_M, multiplyM_powerSum]

theorem plethysmRight_invM : plethysmRight (M⁻¹ • powerSum RationalFunction 1) = divideM.toAlgHom := by
  rw [SymmetricFunction.plethysmRight_scalar_powerSum_one]
  apply SymmetricFunction.power_algHom_ext
  intro k
  change SymmetricFunction.powerScale RationalFunction (fun n => adams n M⁻¹) (powerSum RationalFunction k) =
    divideM (powerSum RationalFunction k)
  simp only [SymmetricFunction.powerScale_powerSum, map_inv₀, adams_M, divideM_powerSum]

theorem plethysmRight_qMinusOne :
    plethysmRight ((q - 1) • powerSum RationalFunction 1) = qMinusOne.toAlgHom := by
  rw [SymmetricFunction.plethysmRight_scalar_powerSum_one]
  apply SymmetricFunction.power_algHom_ext
  intro k
  change SymmetricFunction.powerScale RationalFunction (fun n => adams n (q - 1)) (powerSum RationalFunction k) =
    qMinusOne (powerSum RationalFunction k)
  simp only [SymmetricFunction.powerScale_powerSum, map_sub, map_one, adams_q, qMinusOne_powerSum]

theorem plethysm_M (f : Symmetric) : plethysm f (M • powerSum RationalFunction 1) = multiplyM f :=
  DFunLike.congr_fun plethysmRight_M f

theorem plethysm_invM (f : Symmetric) : plethysm f (M⁻¹ • powerSum RationalFunction 1) = divideM f :=
  DFunLike.congr_fun plethysmRight_invM f

theorem plethysm_qMinusOne (f : Symmetric) :
    plethysm f ((q - 1) • powerSum RationalFunction 1) = qMinusOne f :=
  DFunLike.congr_fun plethysmRight_qMinusOne f

/-- One alphabet detects equality after (q-1)X when its size is at least the homogeneous degree. -/
theorem eq_of_specialize_qMinusOne {d N : ℕ} (hN : d ≤ N) {f g : Symmetric}
    (hf : SymmetricFunction.IsHomogeneous f d) (hg : SymmetricFunction.IsHomogeneous g d)
    (h : SymmetricFunction.specialize RationalFunction N (qMinusOne f) =
      SymmetricFunction.specialize RationalFunction N (qMinusOne g)) : f = g := by
  apply qMinusOne_injective
  exact SymmetricFunction.eq_of_specialize_of_degree_le RationalFunction hN
    (SymmetricFunction.degree_le_of_isHomogeneous (qMinusOne_isHomogeneous hf))
    (SymmetricFunction.degree_le_of_isHomogeneous (qMinusOne_isHomogeneous hg)) h

theorem eq_of_specialize_plethysm_qMinusOne {d N : ℕ} (hN : d ≤ N) {f g : Symmetric}
    (hf : SymmetricFunction.IsHomogeneous f d) (hg : SymmetricFunction.IsHomogeneous g d)
    (h : SymmetricFunction.specialize RationalFunction N (plethysm f ((q - 1) • powerSum RationalFunction 1)) =
      SymmetricFunction.specialize RationalFunction N (plethysm g ((q - 1) • powerSum RationalFunction 1))) : f = g := by
  rw [plethysm_qMinusOne, plethysm_qMinusOne] at h
  exact eq_of_specialize_qMinusOne hN hf hg h

end LeanSF.CoefficientField
