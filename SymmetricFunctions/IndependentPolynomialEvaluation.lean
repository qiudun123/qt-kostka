module

public import SymmetricFunctions.IndependentKernelNodes

/-! Independent-node evaluation is the faithful polynomial-to-fraction-field map; one-node shifts are actual polynomial substitutions. -/

@[expose] public section

namespace LeanSF.FiniteKernel

variable {K σ : Type*}

theorem independentNode_aeval [CommRing K] [IsDomain K] (P : MvPolynomial σ K) :
    MvPolynomial.aeval (independentNode K) P =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) P := by
  have h : MvPolynomial.aeval (independentNode K : σ → FractionRing (MvPolynomial σ K)) =
      IsScalarTower.toAlgHom K (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) := by
    ext j
    rw [MvPolynomial.aeval_X]
    rfl
  exact DFunLike.congr_fun h P

theorem independentNode_aeval_injective [CommRing K] [IsDomain K] :
    Function.Injective (MvPolynomial.aeval (R := K) (independentNode K : σ → FractionRing (MvPolynomial σ K))) := by
  intro P Q h
  apply IsFractionRing.injective (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
  simpa only [independentNode_aeval] using h

noncomputable def variableRescale [CommSemiring K] [DecidableEq σ] (j : σ) (a : K) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  MvPolynomial.aeval (Function.update MvPolynomial.X j (MvPolynomial.C a * MvPolynomial.X j))

theorem aeval_variableRescale {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [DecidableEq σ] (u : σ → S) (i : σ) (a : R) (f : MvPolynomial σ R) :
    MvPolynomial.aeval u (variableRescale i a f) =
      MvPolynomial.aeval (Function.update u i (algebraMap R S a * u i)) f := by
  rw [variableRescale, MvPolynomial.comp_aeval_apply]
  apply congrArg (fun v : σ → S => MvPolynomial.aeval v f)
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  · simp only [Function.update_of_ne hj, MvPolynomial.aeval_X]

theorem independentNode_variableRescale [CommRing K] [IsDomain K] [DecidableEq σ]
    (j : σ) (a : K) (P : MvPolynomial σ K) :
    MvPolynomial.aeval (independentNode K) (variableRescale j a P) =
      MvPolynomial.aeval (Function.update (independentNode K) j
          (algebraMap K (FractionRing (MvPolynomial σ K)) a * independentNode K j)) P :=
  aeval_variableRescale (independentNode K) j a P

end LeanSF.FiniteKernel
