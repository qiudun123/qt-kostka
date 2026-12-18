module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Tactic.Abel

/-!
# Finite type A Hecke algebra by generators and relations

The indices start at zero. The presentation uses the normalization with
roots t and -1 over an arbitrary commutative ring. No invertibility or
semisimplicity assumption is needed for the universal property.
-/

@[expose] public section

namespace LeanSF.TypeAHecke

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- Generator families whose quadratic, braid and distant relations hold.
Adjacent and distant pairs are listed from left to right. -/
def Relations (n : ℕ) (t : R) (U : Fin (n - 1) → A) : Prop :=
  (∀ i, U i * U i = (t - 1) • U i + algebraMap R A t) ∧
  (∀ i j, i.val + 1 = j.val → U i * U j * U i = U j * U i * U j) ∧
  (∀ i j, i.val + 1 < j.val → U i * U j = U j * U i)

/-- The expanded quadratic equation agrees with the factored convention. -/
theorem quadratic_iff (t : R) (a : A) :
    a * a = (t - 1) • a + algebraMap R A t ↔
    (a - algebraMap R A t) * (a + 1) = 0 := by
  rw [sub_mul, mul_add, mul_one, mul_add, mul_one, ← Algebra.smul_def, sub_smul,
    one_smul, sub_eq_zero]
  constructor <;> intro h
  · rw [h]
    abel
  · calc
      _ = a * a + a - a := (add_sub_cancel_right _ _).symm
      _ = _ := by rw [h]; abel

/-- Pairs to be identified in the free associative algebra. -/
def definingPairs (n : ℕ) (t : R) (x y : FreeAlgebra R (Fin (n - 1))) : Prop :=
  let U : Fin (n - 1) → FreeAlgebra R (Fin (n - 1)) := FreeAlgebra.ι R
  (∃ i, x = U i * U i ∧ y = (t - 1) • U i + algebraMap R _ t) ∨
  (∃ i j, i.val + 1 = j.val ∧ x = U i * U j * U i ∧ y = U j * U i * U j) ∨
  (∃ i j, i.val + 1 < j.val ∧ x = U i * U j ∧ y = U j * U i)

/-- The unital algebra on n strands, including the ranks zero and one. -/
abbrev Hecke (n : ℕ) (t : R) := RingQuot (definingPairs n t)

/-- The images of the simple generators in the quotient. -/
noncomputable def generator (n : ℕ) (t : R) (i : Fin (n - 1)) : Hecke n t :=
  RingQuot.mkAlgHom R (definingPairs n t) (FreeAlgebra.ι R i)

/-- The quotient generators satisfy all three families of equations. -/
theorem generator_relations (n : ℕ) (t : R) : Relations n t (generator n t) := by
  let U : Fin (n - 1) → FreeAlgebra R (Fin (n - 1)) := FreeAlgebra.ι R
  unfold generator
  refine ⟨fun i => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · have hr : definingPairs n t (U i * U i) ((t - 1) • U i + algebraMap R _ t) :=
      .inl ⟨i, rfl, rfl⟩
    simpa only [map_mul, map_add, map_smul, AlgHom.commutes] using RingQuot.mkAlgHom_rel R hr
  · have hr : definingPairs n t (U i * U j * U i) (U j * U i * U j) :=
      .inr (.inl ⟨i, j, h, rfl, rfl⟩)
    simpa only [map_mul] using RingQuot.mkAlgHom_rel R hr
  · have hr : definingPairs n t (U i * U j) (U j * U i) :=
      .inr (.inr ⟨i, j, h, rfl, rfl⟩)
    simpa only [map_mul] using RingQuot.mkAlgHom_rel R hr

variable {n : ℕ} {t : R} {U : Fin (n - 1) → A}

/-- Evaluation on a family satisfying the relations identifies defining pairs. -/
theorem respects_pairs (h : Relations n t U) :
    ∀ ⦃x y⦄, definingPairs n t x y → FreeAlgebra.lift R U x = FreeAlgebra.lift R U y := by
  intro x y hr
  rcases hr with ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
  · simp only [map_mul, map_add, map_smul, AlgHom.commutes, FreeAlgebra.lift_ι_apply, h.1]
  · simp only [map_mul, FreeAlgebra.lift_ι_apply, h.2.1 i j hij]
  · simp only [map_mul, FreeAlgebra.lift_ι_apply, h.2.2 i j hij]

/-- The representation induced by a generator family. -/
noncomputable def lift (h : Relations n t U) : Hecke n t →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R U, respects_pairs h⟩

/-- The induced representation has the prescribed generator images. -/
theorem lift_generator (h : Relations n t U) (i : Fin (n - 1)) :
    lift h (generator n t i) = U i := by
  rw [lift, generator, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- A homomorphism out of the Hecke algebra is determined on simple generators. -/
theorem hom_ext {f g : Hecke n t →ₐ[R] A}
    (h : ∀ i, f (generator n t i) = g (generator n t i)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  exact funext h

/-- The generator family of every representation satisfies the relations. -/
theorem map_relations (f : Hecke n t →ₐ[R] A) :
    Relations n t (fun i => f (generator n t i)) := by
  obtain ⟨hq, hb, hd⟩ := generator_relations n t
  refine ⟨fun i => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · rw [← map_mul, hq, map_add, map_smul, AlgHom.commutes]
  · rw [← map_mul, ← map_mul, hb i j h, map_mul, map_mul]
  · rw [← map_mul, hd i j h, map_mul]

open MulOpposite

/-- Passage to the opposite algebra preserves the three equations. -/
theorem relations_op (h : Relations n t U) :
    Relations n t (fun i => op (U i)) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · exact congrArg op (h.1 i)
  · apply unop_injective
    simp only [unop_mul, unop_op, ← mul_assoc, h.2.1 i j hij]
  · exact congrArg op (h.2.2 i j hij).symm

/-- Reversal of products, fixing every generator. This converts any right
module into a left module with identical generator actions. -/
noncomputable def reversal (n : ℕ) (t : R) : Hecke n t →ₐ[R] (Hecke n t)ᵐᵒᵖ :=
  lift (relations_op (generator_relations n t))

/-- Each generator is fixed under reversal. -/
theorem reversal_generator (n : ℕ) (t : R) (i : Fin (n - 1)) :
    reversal n t (generator n t i) = op (generator n t i) :=
  lift_generator _ i

/-- Reversal is an anti-involution, including the two generator-free ranks. -/
theorem reversal_involutive (n : ℕ) (t : R) :
    Function.Involutive (fun a => unop (reversal n t a)) := by
  have e : (AlgHom.opComm (reversal n t)).comp (reversal n t) = AlgHom.id R (Hecke n t) := by
    apply hom_ext
    intro i
    rw [AlgHom.comp_apply, reversal_generator]
    change unop (reversal n t (generator n t i)) = generator n t i
    rw [reversal_generator, unop_op]
  exact fun a => DFunLike.congr_fun e a

end LeanSF.TypeAHecke
