module

public import SymmetricFunctions.D0Operator
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import all Mathlib.RingTheory.OreLocalization.Basic

/-! The actual original homogeneous D0 exposed through the standard endomorphism interface, with pointwise and stable-polynomial semantics. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem rationalFunction_semiring_coherence :
    (inferInstance : Semiring RationalFunction) =
      (inferInstance : CommRing RationalFunction).toCommSemiring.toSemiring := by
  with_unfolding_all rfl

theorem homogeneous_addMonoid_coherence (n : ℕ) :
    (inferInstance : AddCommMonoid (homogeneousSubmodule RationalFunction n)) =
      (inferInstance : AddCommGroup (homogeneousSubmodule RationalFunction n)).toAddCommMonoid := by
  with_unfolding_all rfl

@[expose, instance_reducible] noncomputable def D0SpectralModule (n : ℕ) :
    @Module RationalFunction (homogeneousSubmodule RationalFunction n)
      (inferInstance : CommRing RationalFunction).toCommSemiring.toSemiring
      (inferInstance : AddCommGroup (homogeneousSubmodule RationalFunction n)).toAddCommMonoid := by
  with_unfolding_all exact (inferInstance : Module RationalFunction (homogeneousSubmodule RationalFunction n))

noncomputable def D0SpectralEnd (n : ℕ) :
    @Module.End RationalFunction (homogeneousSubmodule RationalFunction n)
      (inferInstance : CommRing RationalFunction).toCommSemiring.toSemiring
      (inferInstance : AddCommGroup (homogeneousSubmodule RationalFunction n)).toAddCommMonoid
      (D0SpectralModule n) := by
  with_unfolding_all exact D0Homogeneous n

instance D0SpectralModule_finite (n : ℕ) :
    @Module.Finite RationalFunction (homogeneousSubmodule RationalFunction n)
      (inferInstance : CommRing RationalFunction).toCommSemiring.toSemiring
      (inferInstance : AddCommGroup (homogeneousSubmodule RationalFunction n)).toAddCommMonoid
      (D0SpectralModule n) := by
  with_unfolding_all exact homogeneousModuleFinite RationalFunction n

instance D0SpectralModule_free (n : ℕ) :
    @Module.Free RationalFunction (homogeneousSubmodule RationalFunction n)
      (inferInstance : CommRing RationalFunction).toCommSemiring.toSemiring
      (inferInstance : AddCommGroup (homogeneousSubmodule RationalFunction n)).toAddCommMonoid
      (D0SpectralModule n) := by
  with_unfolding_all exact homogeneousModuleFree RationalFunction n

abbrev D0SpectralBasis (n : ℕ) :=
  @Module.Basis (Nat.Partition n) RationalFunction (homogeneousSubmodule RationalFunction n)
    (inferInstance : CommRing RationalFunction).toCommSemiring.toSemiring
    (inferInstance : AddCommGroup (homogeneousSubmodule RationalFunction n)).toAddCommMonoid
    (D0SpectralModule n)

abbrev D0SpectralIndependent (n : ℕ)
    (v : Nat.Partition n → homogeneousSubmodule RationalFunction n) : Prop :=
  let G := (inferInstance : AddCommGroup (homogeneousSubmodule RationalFunction n))
  let : Semiring RationalFunction := (inferInstance : CommRing RationalFunction).toCommSemiring.toSemiring
  let : AddCommMonoid (homogeneousSubmodule RationalFunction n) := G.toAddCommMonoid
  let : Module RationalFunction (homogeneousSubmodule RationalFunction n) := D0SpectralModule n
  LinearIndependent RationalFunction v

@[simp] theorem D0SpectralEnd_apply (n : ℕ) (f : homogeneousSubmodule RationalFunction n) :
    D0SpectralEnd n f = D0Homogeneous n f := by
  with_unfolding_all rfl

theorem D0SpectralEnd_coe (n : ℕ) (f : homogeneousSubmodule RationalFunction n) :
    (D0SpectralEnd n f).val = D0 f.val := by
  rw [D0SpectralEnd_apply]
  exact D0Homogeneous_eq_D0 n f

end LeanSF.CoefficientField
