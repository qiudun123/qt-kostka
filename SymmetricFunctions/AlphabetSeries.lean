module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Fintype.Option

/-! Elementary and complete generating series for arbitrary finite alphabets. -/

@[expose] public section

universe u v

namespace LeanSF.AlphabetSeries

noncomputable def completeSum {α R : Type*} [Fintype α] [CommSemiring R]
    (a : α → R) (k : ℕ) : R := by
  classical
  exact ∑ s : Sym α k, (s.val.map a).prod

@[simp] theorem completeSum_zero {α R : Type*} [Fintype α] [CommSemiring R]
    (a : α → R) : completeSum a 0 = 1 := by
  classical
  simp [completeSum, Sym.eq_nil_of_card_zero]

theorem completeSum_reindex {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (e : α ≃ β) (a : β → R) (k : ℕ) : completeSum (a ∘ e) k = completeSum a k := by
  classical
  apply Fintype.sum_equiv (Sym.equivCongr e)
  intro s
  simp [Sym.equivCongr, Sym.map, Multiset.map_map]

theorem completeSum_option_succ {α R : Type*} [Fintype α] [CommSemiring R]
    (a : Option α → R) (k : ℕ) :
    completeSum a (k + 1) = a none * completeSum a k + completeSum (a ∘ some) (k + 1) := by
  classical
  let : DecidableEq (Option α) := Classical.decEq _
  let f := fun s : Sym (Option α) (k + 1) => (s.val.map a).prod
  have h := (symOptionSuccEquiv (α := α) (n := k)).symm.sum_comp f
  rw [Fintype.sum_sum_type] at h
  change (∑ s : Sym (Option α) (k + 1), f s) = _
  rw [← h]
  change (∑ s : Sym (Option α) k, ((none ::ₘ s.val).map a).prod) +
    (∑ s : Sym α (k + 1), ((s.val.map some).map a).prod) = _
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_map]
  rw [← Finset.mul_sum]
  rfl

noncomputable def complete {α R : Type*} [Fintype α] [CommSemiring R]
    (a : α → R) : PowerSeries R := PowerSeries.mk (completeSum a)

noncomputable def elementary {R : Type*} [CommRing R] (s : Multiset R) : PowerSeries R :=
  PowerSeries.mk (fun k => (-1 : R) ^ k * s.esymm k)

theorem esymm_cons {R : Type*} [CommSemiring R] (r : R) (s : Multiset R) (k : ℕ) :
    (r ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + r * s.esymm k := by
  simp [Multiset.esymm, Multiset.map_map, Multiset.sum_map_mul_left]

theorem elementary_cons {R : Type*} [CommRing R] (r : R) (s : Multiset R) :
    elementary (r ::ₘ s) = (1 - PowerSeries.C r * PowerSeries.X) * elementary s := by
  ext k
  cases k with
  | zero => simp [elementary]
  | succ k =>
    simp only [elementary, PowerSeries.coeff_mk, sub_mul, one_mul, mul_assoc,
      map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, esymm_cons, pow_succ]
    ring

theorem elementary_eq_prod {R : Type*} [CommRing R] (s : Multiset R) :
    elementary s = (s.map (fun r => 1 - PowerSeries.C r * PowerSeries.X)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    ext k
    cases k with
    | zero => simp [elementary]
    | succ k =>
      have he : (0 : Multiset R).esymm (k + 1) = 0 :=
        Multiset.esymm_of_card_lt (by simp)
      simp [elementary, he]
  | @cons r s ih => simp only [elementary_cons, Multiset.map_cons, Multiset.prod_cons, ih]

theorem complete_option {α R : Type*} [Fintype α] [CommRing R] (a : Option α → R) :
    (1 - PowerSeries.C (a none) * PowerSeries.X) * complete a = complete (a ∘ some) := by
  ext k
  cases k with
  | zero => simp [complete]
  | succ k =>
    simp only [complete, sub_mul, one_mul, mul_assoc, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    rw [completeSum_option_succ]
    ring

theorem elementary_complete {α : Type u} {R : Type v} [Fintype α] [CommRing R] (a : α → R) :
    elementary (Finset.univ.val.map a) * complete a = 1 := by
  classical
  have h : ∀ (β : Type u) [Fintype β] (b : β → R),
      (∏ i, (1 - PowerSeries.C (b i) * PowerSeries.X)) * complete b = 1 := by
    apply Fintype.induction_empty_option
    · intro β γ _ e ih b
      let : Fintype β := Fintype.ofEquiv γ e.symm
      have hr : complete (b ∘ e) = complete b := by
        ext k
        simp only [complete, PowerSeries.coeff_mk, completeSum_reindex]
      have hh := ih (b ∘ e)
      simp only [Function.comp_apply] at hh
      have hp := e.prod_comp (fun i : γ => 1 - PowerSeries.C (b i) * PowerSeries.X)
      rw [hp, hr] at hh
      exact hh
    · intro b
      ext k
      cases k with
      | zero => simp [complete]
      | succ k => simp [complete, completeSum]
    · intro β _ ih b
      rw [Fintype.prod_option, mul_assoc,
        mul_left_comm (1 - PowerSeries.C (b none) * PowerSeries.X) _ (complete b), complete_option]
      exact ih (b ∘ some)
  rw [elementary_eq_prod]
  simpa only [Multiset.map_map, Finset.prod_eq_multiset_prod, Function.comp_def] using h α a

theorem completeSum_X (R α : Type*) [CommSemiring R] [Fintype α] [DecidableEq α] (k : ℕ) :
    completeSum (MvPolynomial.X : α → MvPolynomial α R) k = MvPolynomial.hsymm α R k := by
  classical
  unfold completeSum MvPolynomial.hsymm
  apply Finset.sum_congr
  · ext s
    simp only [Finset.mem_univ]
  · intro s _
    rfl

end LeanSF.AlphabetSeries
