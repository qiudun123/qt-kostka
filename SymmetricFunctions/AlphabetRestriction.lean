module

public import SymmetricFunctions.Stability
public import SymmetricFunctions.HomogeneousSpecialization
public import Mathlib.Algebra.MvPolynomial.Rename

/-! Restricting an actual finite alphabet along any injection preserves elementary specialization. -/

@[expose] public section

namespace LeanSF

theorem esymm_add_zeros {A : Type*} [CommSemiring A] (s t : Multiset A) (k : ℕ)
    (ht : ∀ a ∈ t, a = 0) : (s + t).esymm k = s.esymm k := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    have ha : a = 0 := ht a (Multiset.mem_cons_self a t)
    subst a
    rw [Multiset.add_cons, FiniteSymmetricPolynomial.esymm_zero_cons]
    exact ih (fun b hb => ht b (Multiset.mem_cons_of_mem hb))

theorem killCompl_esymm {σ τ R : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ] [CommSemiring R]
    {f : σ → τ} (hf : Function.Injective f) (k : ℕ) :
    MvPolynomial.killCompl (R := R) hf (MvPolynomial.esymm τ R k) = MvPolynomial.esymm σ R k := by
  classical
  let p : τ → Prop := fun j => j ∈ Set.range f
  let g : τ → MvPolynomial σ R := fun j =>
    if h : j ∈ Set.range f then MvPolynomial.X ((Equiv.ofInjective f hf).symm ⟨j, h⟩) else 0
  have hinside : ∀ i, g (f i) = MvPolynomial.X i := by
    intro i
    have hi : f i ∈ Set.range f := ⟨i, rfl⟩
    dsimp only [g]
    rw [dite_eq_left hi, Equiv.ofInjective_symm_apply]
  have houtside : ∀ j, ¬p j → g j = 0 := by
    intro j hj
    exact dite_eq_right hj
  have hrange : (Finset.univ.val.filter p : Multiset τ) = Finset.univ.val.map f := by
    change ((Finset.univ : Finset τ).filter p).val =
      ((Finset.univ : Finset σ).map ⟨f, hf⟩).val
    apply congrArg Finset.val
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, p,
      Function.Embedding.coeFn_mk]
    simp only [Set.mem_range]
  have hzeros : ∀ a ∈ ((Finset.univ.val.filter (fun j => ¬p j)).map g : Multiset (MvPolynomial σ R)),
      a = 0 := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp ha
    exact houtside j (Multiset.mem_filter.mp hj).2
  have heval : MvPolynomial.killCompl (R := R) hf = MvPolynomial.aeval g := by
    ext j : 1
    by_cases hj : j ∈ Set.range f <;>
      simp only [MvPolynomial.killCompl, MvPolynomial.aeval_X, g, hj, dite_true, dite_false]
  rw [heval, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  rw [← Multiset.filter_add_not p (Finset.univ.val : Multiset τ), Multiset.map_add,
    esymm_add_zeros _ _ k hzeros, hrange, Multiset.map_map]
  have hg : g ∘ f = MvPolynomial.X := funext hinside
  rw [hg, ← MvPolynomial.esymm_eq_multiset_esymm]

namespace SymmetricFunction

theorem killCompl_specialize (R : Type*) [CommSemiring R] {m N : ℕ}
    (f : Fin m → Fin N) (hf : Function.Injective f) (g : SymmetricFunction R) :
    MvPolynomial.killCompl hf (specialize R N g).val = (specialize R m g).val := by
  have heq : (MvPolynomial.killCompl (R := R) hf).comp
      ((MvPolynomial.symmetricSubalgebra (Fin N) R).val.comp (specialize R N)) =
      (MvPolynomial.symmetricSubalgebra (Fin m) R).val.comp (specialize R m) := by
    ext i : 1
    simp only [AlgHom.comp_apply, specialize, MvPolynomial.aeval_X]
    change MvPolynomial.killCompl hf (MvPolynomial.esymm (Fin N) R (i + 1)) =
      MvPolynomial.esymm (Fin m) R (i + 1)
    exact killCompl_esymm hf _
  exact DFunLike.congr_fun heq g

theorem killCompl_injOn_homogeneous_symmetric (R : Type*) [CommRing R] {m N n : ℕ}
    (hnm : n ≤ m) (f : Fin m → Fin N) (hf : Function.Injective f)
    (p q : finiteHomogeneousSubmodule R N n)
    (heq : MvPolynomial.killCompl hf p.val.val = MvPolynomial.killCompl hf q.val.val) : p = q := by
  obtain ⟨a, ha⟩ := homogeneousSpecialize_surjective R N n p
  obtain ⟨b, hb⟩ := homogeneousSpecialize_surjective R N n q
  have ha' : (specialize R N a.val).val = p.val.val := congrArg (fun x => x.val.val) ha
  have hb' : (specialize R N b.val).val = q.val.val := congrArg (fun x => x.val.val) hb
  have hab : a = b := by
    apply homogeneousSpecialize_injective R hnm
    apply Subtype.ext
    apply Subtype.ext
    change (specialize R m a.val).val = (specialize R m b.val).val
    rw [← killCompl_specialize R f hf a.val, ← killCompl_specialize R f hf b.val, ha', hb', heq]
  rw [← ha, ← hb, hab]

end SymmetricFunction
end LeanSF
