module

public import SymmetricFunctions.PartitionProducts

/-! Evaluation of a stable symmetric function at the actual single-letter alphabet {1}. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def oneAlphabet (R : Type*) [CommSemiring R] : SymmetricFunction R →ₐ[R] R :=
  (MvPolynomial.aeval (fun _ : Fin 1 => (1 : R))).comp
    ((MvPolynomial.symmetricSubalgebra (Fin 1) R).val.comp (specialize R 1))

theorem oneAlphabet_powerSumAux (R : Type*) [CommRing R] (k : ℕ) (hk : 0 < k) :
    oneAlphabet R (powerSumAux R k) = 1 := by
  change MvPolynomial.aeval (fun _ : Fin 1 => (1 : R)) (specialize R 1 (powerSumAux R k)).val = 1
  rw [specialize_powerSumAux R 1 k hk]
  simp only [MvPolynomial.psum, map_pow, MvPolynomial.aeval_X, one_pow,
    Finset.univ_unique, Finset.sum_singleton]

theorem oneAlphabet_powerProduct (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n) :
    oneAlphabet R (powerProduct R μ) = 1 := by
  rw [powerProduct, map_multiset_prod, Multiset.map_map]
  have h : μ.parts.map (oneAlphabet R ∘ powerSumAux R) = μ.parts.map (fun _ => (1 : R)) := by
    apply Multiset.map_congr rfl
    intro k hk
    exact oneAlphabet_powerSumAux R k (μ.parts_pos hk)
  rw [h]
  simp

end LeanSF.SymmetricFunction
