module

public import Papers.QtKostka.TableauSeparation

/-!
# Separating a pair of tableaux in the algebra

A normalized linear factor in one Murphy element keeps the desired
coordinate and kills another one. Recording how the factor acts after
an arbitrary algebra element avoids a choice of multiplication order.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- The specified row of the operator in its own shape. -/
noncomputable def tableauRead (x : ShapedTableau n) (p : Hecke n (tau n))
    (f : TableauSpace x.1) : ColorField n :=
  tableauAction x.1 p f x.2

/-- A linear factor in the content of one label, with prescribed root. -/
noncomputable def spectralFactor (a : Fin n) (r c : ColorField n) :
    Hecke n (tau n) := c • (contentElement n a - algebraMap (ColorField n) _ r)

/-- The factor acts diagonally after any preceding action. -/
theorem spectralFactor_read (x : ShapedTableau n) (a : Fin n) (r c : ColorField n)
    (p : Hecke n (tau n)) (f : TableauSpace x.1) :
    tableauRead x (spectralFactor a r c * p) f =
      c * (tableauSpectrum x a - r) * tableauRead x p f := by
  rw [tableauRead, spectralFactor, map_mul, map_smul, map_sub, AlgHom.commutes,
    Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, contentElement_apply,
    tableauRead, tableauSpectrum, mul_assoc, sub_mul]

/-- There exists a normalized scalar factor separating any two different tableaux. -/
theorem tableau_pair_separator {x y : ShapedTableau n} (hne : x ≠ y) :
    ∃ (a : Fin n) (c : ColorField n),
      c * (tableauSpectrum x a - tableauSpectrum y a) = 1 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have hh := (tableauSpectrum_injective n).ne hne
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hh
  exact ⟨a,_,inv_mul_cancel₀ (sub_ne_zero.mpr ha)⟩

/-- Retain x, annihilate y, and preserve every row that already vanished. -/
theorem tableau_separate_step {x y : ShapedTableau n} (hne : x ≠ y)
    (p : Hecke n (tau n)) :
    ∃ q : Hecke n (tau n),
      (∀ f, tableauRead x q f = tableauRead x p f) ∧
      (∀ f, tableauRead y q f = 0) ∧
      (∀ z : ShapedTableau n, ∀ f, tableauRead z p f = 0 → tableauRead z q f = 0) := by
  obtain ⟨a,c,h⟩ := tableau_pair_separator hne
  refine ⟨spectralFactor a (tableauSpectrum y a) c * p, ?_, ?_, ?_⟩
  · intro f
    rw [spectralFactor_read, h, one_mul]
  · intro f
    rw [spectralFactor_read, sub_self, mul_zero, zero_mul]
  · intro z f hz
    rw [spectralFactor_read, hz, mul_zero]

end LeanSF.QtKostka
