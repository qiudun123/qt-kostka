module

public import Papers.QtKostka.LabelBlocks
public import Papers.QtKostka.HeckeActions

/-!
# Block invariants and values on neighboring fillings

The same subspace construction applies to every linear action on the
given module, as well as to a stable subspace inside an ambient function
space. The condition is imposed only on internal simple generators.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- An eigenvector condition simultaneous over the internal simple indices. -/
def BlockFixed (α : Fin k → ℕ) (t : K) (U : Fin (n - 1) → Module.End K V) (v : V) : Prop :=
  ∀ i, Internal α i → U i v = t • v

/-- Block invariants in a subspace, represented in its given ambient space. -/
def blockInvariants (α : Fin k → ℕ) (t : K) (U : Fin (n - 1) → Module.End K V)
    (Y : Submodule K V) : Submodule K V where
  carrier := {v | v ∈ Y ∧ BlockFixed α t U v}
  zero_mem' := ⟨Y.zero_mem, fun i _ => by rw [map_zero, smul_zero]⟩
  add_mem' := by
    rintro v w ⟨hv, hf⟩ ⟨hw, hg⟩
    exact ⟨Y.add_mem hv hw, fun i hi => by rw [map_add, hf i hi, hg i hi, smul_add]⟩
  smul_mem' := by
    rintro a v ⟨hv, hf⟩
    exact ⟨Y.smul_mem a hv, fun i hi => by rw [map_smul, hf i hi, smul_comm]⟩

/-- Membership expresses the original internal-generator test. -/
theorem mem_blockInvariants {α : Fin k → ℕ} {t : K} {U : Fin (n - 1) → Module.End K V}
    {Y : Submodule K V} {v : V} :
    v ∈ blockInvariants α t U Y ↔ v ∈ Y ∧ BlockFixed α t U v := Iff.rfl

/-- Invariants in any left module given by a unital algebra representation. -/
noncomputable def moduleInvariants (α : Fin k → ℕ) (t : K)
    (ρ : TypeAHecke.Hecke n t →ₐ[K] Module.End K V) : Submodule K V :=
  blockInvariants α t (fun i => ρ (TypeAHecke.generator n t i)) ⊤

/-- Each geometric sum in the Hecke criterion is nonzero individually. -/
theorem hecke_geometric_ne_zero {m : ℕ} (hm : m < n) :
    (∑ j ∈ Finset.range (m + 1), tau n ^ j) ≠ 0 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact (Finset.prod_ne_zero_iff.mp (hecke_product_ne_zero n)) m (Finset.mem_range.mpr hm)

/-- The two eigenvalues are distinct whenever a generator exists. -/
theorem one_add_tau_ne_zero (hn : 1 < n) : 1 + tau n ≠ 0 := by
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
    using hecke_geometric_ne_zero hn

/-- Both operators subtract to the same reversed difference on a two-point orbit. -/
theorem orbitExchange_sub {L : Type*} [Field L] (t : L) {x : Fin n → L} (hx : Function.Injective x)
    {i j : Fin n} (hij : i ≠ j) (f : StandardWord n → L) (T : StandardWord n) :
    orbitExchange t x i j f T - orbitExchange t x i j f (switchLetters i j T) =
    f (switchLetters i j T) - f T := by
  simp only [orbitExchange_apply, switchLetters_twice, wordCoordinates_switch,
    Equiv.swap_apply_left, Equiv.swap_apply_right, exchange, moveWeight,
    stay_reverse t ((wordCoordinates_injective hx T).ne hij)]
  ring

/-- The full eigenspace test is independent of the orientation. -/
theorem fillingOperator_fixed_iff (μ : Nat.Partition n) (rev : Bool) (i : Fin (n - 1))
    (f : StandardWord n → ColorField n) :
    fillingOperator μ rev i f = tau n • f ↔ ∀ T, f (adjacentWord i T) = f T := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have h := orbitExchange_sub (tau n) (readingValues_injective μ) (fromLetter_ne rev i) f
  constructor
  · intro hf T
    have e := h T
    rw [switch_ordered] at e
    change fillingOperator μ rev i f T - fillingOperator μ rev i f (adjacentWord i T) =
      f (adjacentWord i T) - f T at e
    rw [hf, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at e
    have he : (1 + tau n) * (f T - f (adjacentWord i T)) = 0 := by linear_combination e
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (one_add_tau_ne_zero (by have h := i.isLt; omega)))).symm
  · intro hf
    funext T
    change orbitExchange (tau n) (readingValues μ) (fromLetter rev i) (toLetter rev i) f T =
      tau n * f T
    rw [orbitExchange_apply, switch_ordered, show
      f (switchLetters (smallLetter i) (largeLetter i) T) = f T from hf T, exchange, moveWeight]
    ring

end LeanSF.QtKostka
