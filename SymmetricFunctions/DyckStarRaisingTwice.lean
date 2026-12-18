module

public import SymmetricFunctions.DyckRankCommutator

/-! Two actual starred raisings are symmetric in their two new marked
variables, without a symmetry premise on the old input. -/

@[expose] public section

namespace LeanSF.CoefficientField.DyckPolynomial

open SymmetricFunction

theorem raiseStar_twice_rename_swap (j : ℕ) (F : Level j) :
    MvPolynomial.rename (Equiv.swap (0 : Fin (j + 2)) 1)
      (raiseStar (j + 1) (raiseStar j F)) =
        raiseStar (j + 1) (raiseStar j F) := by
  let s : Equiv.Perm (Fin (j + 2)) := Equiv.swap 0 1
  have hC (f : Symmetric) :
      MvPolynomial.rename s (raiseStar (j + 1) (addMarked j f)) =
        raiseStar (j + 1) (addMarked j f) := by
    have h : ((MvPolynomial.rename s).restrictScalars RationalFunction).comp
        ((raiseStar (j + 1)).comp (addMarked j)) =
          (raiseStar (j + 1)).comp (addMarked j) := by
      apply power_algHom_ext
      intro n
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, addMarked_powerSum,
        map_add, map_smul, map_pow, raiseStar_C, raiseStar_X,
        MvPolynomial.rename_C, MvPolynomial.rename_X, Fin.succ_zero_eq_one,
        s, Equiv.swap_apply_left, Equiv.swap_apply_right]
      abel
    exact DFunLike.congr_fun h f
  change MvPolynomial.rename s (raiseStar (j + 1) (raiseStar j F)) = _
  induction F using MvPolynomial.induction_on with
  | C f => simpa only [raiseStar_C] using hC f
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
      simp only [map_mul, raiseStar_X, MvPolynomial.rename_X, hP]
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one _)]

theorem markedHecke_raiseStar_twice (j : ℕ) (F : Level j) :
    markedHecke (show (0 : Fin (j + 2)) ≠ 1 from Fin.zero_ne_one)
      (raiseStar (j + 1) (raiseStar j F)) =
        raiseStar (j + 1) (raiseStar j F) := by
  exact markedHecke_symmetric _ _ (raiseStar_twice_rename_swap j F)

end LeanSF.CoefficientField.DyckPolynomial
