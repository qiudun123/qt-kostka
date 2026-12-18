module

public import SymmetricFunctions.ScalarPlethysticEvaluation
public import SymmetricFunctions.DiagramSpectralData
import all Mathlib.RingTheory.OreLocalization.Basic

/-! The actual B and B-1 alphabets; the latter remains virtual on the empty diagram. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem adams_cellParameterWeight (n : ℕ+) (c : ℕ × ℕ) :
    adams n (cellParameterWeight c) = cellParameterWeight c ^ (n : ℕ) := by
  with_unfolding_all
    simp only [cellParameterWeight, map_mul, map_pow, adams_q, adams_t, mul_pow, ← pow_mul]
    rw [Nat.mul_comm (n : ℕ) c.2, Nat.mul_comm (n : ℕ) c.1]

theorem adams_diagramB (n : ℕ+) (D : YoungDiagram) :
    adams n (diagramB D) = ∑ c ∈ D.cells, cellParameterWeight c ^ (n : ℕ) := by
  rw [diagramB_eq_sum, map_sum]
  exact Finset.sum_congr rfl (fun c _ => adams_cellParameterWeight n c)

@[expose] noncomputable def diagramAlphabet (D : YoungDiagram) :
    Symmetric →ₐ[RationalFunction] RationalFunction := scalarAlphabet (diagramB D)

@[expose] noncomputable def diagramPrimeAlphabet (D : YoungDiagram) :
    Symmetric →ₐ[RationalFunction] RationalFunction := scalarAlphabet (diagramB D - 1)

@[simp] theorem diagramAlphabet_powerSum (D : YoungDiagram) (n : ℕ+) :
    diagramAlphabet D (powerSum RationalFunction n) =
      ∑ c ∈ D.cells, cellParameterWeight c ^ (n : ℕ) := by
  rw [diagramAlphabet, scalarAlphabet_powerSum, adams_diagramB]

@[simp] theorem diagramPrimeAlphabet_powerSum (D : YoungDiagram) (n : ℕ+) :
    diagramPrimeAlphabet D (powerSum RationalFunction n) =
      (∑ c ∈ D.cells, cellParameterWeight c ^ (n : ℕ)) - 1 := by
  rw [diagramPrimeAlphabet, scalarAlphabet_powerSum, map_sub, map_one, adams_diagramB]

theorem diagramAlphabet_plethysm (D : YoungDiagram) (f : Symmetric) :
    plethysm f (MvPolynomial.C (diagramB D)) = MvPolynomial.C (diagramAlphabet D f) :=
  plethysm_scalarAlphabet (diagramB D) f

theorem diagramPrimeAlphabet_plethysm (D : YoungDiagram) (f : Symmetric) :
    plethysm f (MvPolynomial.C (diagramB D - 1)) = MvPolynomial.C (diagramPrimeAlphabet D f) :=
  plethysm_scalarAlphabet (diagramB D - 1) f

theorem diagramPrimeAlphabet_powerSum_of_pos (D : YoungDiagram) (hD : 0 < D.card) (n : ℕ+) :
    diagramPrimeAlphabet D (powerSum RationalFunction n) =
      ∑ c ∈ D.cells.erase (0, 0), cellParameterWeight c ^ (n : ℕ) := by
  rw [diagramPrimeAlphabet_powerSum]
  have h := Finset.sum_erase_add D.cells (fun c => cellParameterWeight c ^ (n : ℕ))
    ((diagramOrigin_mem_iff D).mpr hD)
  rw [cellParameterWeight_origin, one_pow] at h
  exact (eq_sub_iff_add_eq.mpr h).symm

@[simp] theorem diagramAlphabet_bot : diagramAlphabet ⊥ = zeroAlphabet RationalFunction := by
  rw [diagramAlphabet, diagramB_bot, scalarAlphabet_zero]

@[simp] theorem diagramPrimeAlphabet_bot : diagramPrimeAlphabet ⊥ = scalarAlphabet (-1) := by
  rw [diagramPrimeAlphabet, diagramB_bot, zero_sub]

@[simp] theorem diagramPrimeAlphabet_bot_powerSum (n : ℕ+) :
    diagramPrimeAlphabet ⊥ (powerSum RationalFunction n) = -1 := by
  rw [diagramPrimeAlphabet_bot, scalarAlphabet_neg_one_powerSum]

end LeanSF.CoefficientField
