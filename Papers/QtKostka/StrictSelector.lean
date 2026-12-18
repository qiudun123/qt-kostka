module

public import Papers.QtKostka.SignClasses

/-!
# Separating the surviving classes

Send each word vector to the coordinate vector of its blockwise
sorted representative if this is strictly increasing, and to zero
otherwise. Every sign relation goes to zero.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}
    {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    {B : Module.Basis (ContentWords n α) K V} {U : Fin (n-1) → Module.End K V}
    {t : K} {w : ContentWords n α} {i : Fin (n-1)}

/-- Coordinates indexed by the desired classes. -/
noncomputable def strictCoordinates (K : Type*) [Field K] (n : ℕ) (α : Fin k → ℕ)
    (β : Fin l → ℕ) : Module.Basis (StrictWords n α β) K (StrictWords n α β → K) :=
  Pi.basisFun K _

/-- The coordinate prescribed by a sorted representative, or zero if it is repeated. -/
noncomputable def strictValue (K : Type*) [Field K] (β : Fin l → ℕ) (w : ContentWords n α) :
    StrictWords n α β → K :=
  if h : BlockStrict β w.val then strictCoordinates K n α β ⟨w,h⟩ else 0

/-- Linear extension from the word basis. -/
noncomputable def strictSelector (β : Fin l → ℕ) (B : Module.Basis (ContentWords n α) K V) :
    V →ₗ[K] (StrictWords n α β → K) :=
  B.constr K fun w => strictValue K β (blockSort β w)

omit [CharP K 2] in
/-- Evaluation of the selector on a word vector. -/
theorem strictSelector_apply (β : Fin l → ℕ) (B : Module.Basis (ContentWords n α) K V)
    (w : ContentWords n α) :
    strictSelector β B (B w) = strictValue K β (blockSort β w) := by
  rw [strictSelector, Module.Basis.constr_basis]

/-- Each generating relation evaluated on a basis vector goes to zero. -/
theorem IsWordAction.selector_zero (h : IsWordAction B t U) (hβ : IsWeakComposition n β)
    (hi : Internal β i) (w : ContentWords n α) :
    strictSelector β B (U i (B w) + B w) = 0 := by
  rcases lt_trichotomy (w.val (smallLetter i)) (w.val (largeLetter i)) with hr | he | hf
  · rw [h.sign_rise hr, map_sub, strictSelector_apply, strictSelector_apply,
      blockSort_step hβ hi, sub_self]
  · rw [h.sign_equal he, map_smul, strictSelector_apply, strictValue,
      dite_eq_right (blockSort_not_strict hi he), smul_zero]
  · rw [h.sign_fall hf, map_smul, map_sub, strictSelector_apply, strictSelector_apply,
      blockSort_step hβ hi, sub_self, smul_zero]

/-- All the sign relations lie in the kernel of the selector. -/
theorem IsWordAction.relations_le (h : IsWordAction B t U) (hβ : IsWeakComposition n β) :
    signRelations β U ≤ LinearMap.ker (strictSelector β B) := by
  apply signRelations_le.mpr
  intro i hi v
  have he : (strictSelector β B).comp (U i + 1) = 0 := by
    apply B.ext
    intro w
    rw [LinearMap.comp_apply, LinearMap.add_apply, Module.End.one_apply,
      h.selector_zero hβ hi, LinearMap.zero_apply]
  exact LinearMap.mem_ker.mpr (DFunLike.congr_fun he v)

/-- The coordinate selector descends to the sign quotient. -/
noncomputable def IsWordAction.selector (h : IsWordAction B t U) (hβ : IsWeakComposition n β) :
    SignQuotient β U →ₗ[K] (StrictWords n α β → K) :=
  (signRelations β U).liftQ (strictSelector β B) (h.relations_le hβ)

/-- Evaluation on each quotient class. -/
theorem IsWordAction.selector_class (h : IsWordAction B t U) (hβ : IsWeakComposition n β)
    (w : ContentWords n α) :
    h.selector hβ (signClass β U B w) = strictValue K β (blockSort β w) := by
  rw [IsWordAction.selector, signClass, Submodule.mkQ_apply, Submodule.liftQ_apply,
    strictSelector_apply]

end LeanSF.QtKostka
