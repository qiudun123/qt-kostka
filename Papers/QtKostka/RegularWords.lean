module

public import Papers.QtKostka.InducedBasis
public import Papers.QtKostka.SingleBlocks

/-!
# The regular representation from singleton words

For singleton content there is no internal condition on the generator.
Apply the extension property to the identity element of the algebra
in its left regular representation. This proves faithfulness on the
cyclic vector and gives the inverse of the orbit map.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke

variable {n : ℕ} {R : Type*} [CommRing R] {t : R}

/-- Evaluation of the regular word action on the initial word. -/
noncomputable def regularOrbit (n : ℕ) (t : R) :
    Hecke n t →ₗ[R] WordModule R n (onesContent n) :=
  (wordAction n (onesContent n) t).toLinearMap.flip (sortedVector R (onesContent_total n))

/-- Its value is the action of the element on the cyclic vector. -/
theorem regularOrbit_apply (x : Hecke n t) :
    regularOrbit n t x = wordAction n (onesContent n) t x (sortedVector R (onesContent_total n)) :=
  rfl

/-- The inverse candidate sends the sorted vector to the algebra unit. -/
noncomputable def regularExtension (n : ℕ) (t : R) :
    WordModule R n (onesContent n) →ₗ[R] Hecke n t :=
  wordExtend (onesContent n) (Algebra.lmul R (Hecke n t)) 1

/-- Intertwining follows from the absence of internal generators. -/
theorem regularExtension_mem (n : ℕ) (t : R) :
    regularExtension n t ∈
      heckeHom (wordAction n (onesContent n) t) (Algebra.lmul R (Hecke n t)) :=
  wordExtend_mem (mem_fixedSpace.mpr fun i hi => (not_internal_ones i hi).elim)

/-- Evaluation on the initial word loses no elements of the algebra. -/
theorem regularExtension_orbit (n : ℕ) (t : R) :
    (regularExtension n t).comp (regularOrbit n t) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, regularOrbit_apply, mem_heckeHom.mp (regularExtension_mem n t),
    regularExtension, wordExtend_sorted]
  exact mul_one x

/-- The leftmost product of a singleton word carries the sorted vector to that word. -/
theorem regularOrbit_basis (w : ContentWords n (onesContent n)) (t : R) :
    regularOrbit n t (rowProduct n t (leftmostSteps w.val)) = wordBasis R n _ w :=
  rowProduct_leftmost w t

/-- Every singleton word vector lies in the orbit of the algebra unit. -/
theorem regularOrbit_extension (n : ℕ) (t : R) :
    (regularOrbit n t).comp (regularExtension n t) = LinearMap.id := by
  apply (wordBasis R n (onesContent n)).ext
  intro w
  rw [LinearMap.id_apply, ← regularOrbit_basis w t, LinearMap.comp_apply,
    show ∀ x, regularExtension n t (regularOrbit n t x) = x from
      fun x => DFunLike.congr_fun (regularExtension_orbit n t) x]

/-- The regular module has precisely the basis indexed by singleton words. -/
noncomputable def regularWords (n : ℕ) (t : R) :
    Hecke n t ≃ₗ[R] WordModule R n (onesContent n) :=
  LinearEquiv.ofLinearMap _ _ (regularOrbit_extension n t) (regularExtension_orbit n t)

end LeanSF.QtKostka
