module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Fin.Basic

/-! Canonical finite ranks of distinct ordered keys, with the exact sorting fiber. -/

@[expose] public section

namespace LeanSF.FiniteKeyRank

variable {n : ℕ} {α : Type*} [LinearOrder α]

noncomputable def imageEquiv (key : Fin n → α) (hkey : Function.Injective key) :
    Fin n ≃ (Finset.univ.image key : Finset α) := by
  classical
  exact Equiv.ofBijective (fun i => ⟨key i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun i j h => hkey (congrArg Subtype.val h), fun x => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i, Subtype.ext hi⟩⟩

noncomputable def rank (key : Fin n → α) (hkey : Function.Injective key) :
    Equiv.Perm (Fin n) := by
  classical
  exact (imageEquiv key hkey).trans
    ((Finset.univ.image key).orderIsoOfFin (by
      rw [Finset.card_image_of_injective _ hkey, Finset.card_univ, Fintype.card_fin])).symm.toEquiv

theorem rank_lt_iff (key : Fin n → α) (hkey : Function.Injective key) (i j : Fin n) :
    rank key hkey i < rank key hkey j ↔ key i < key j := by
  classical
  let e := (Finset.univ.image key).orderIsoOfFin (by
    rw [Finset.card_image_of_injective _ hkey, Finset.card_univ, Fintype.card_fin])
  change e.symm (imageEquiv key hkey i) < e.symm (imageEquiv key hkey j) ↔ _
  exact e.symm.lt_iff_lt

theorem key_inverse_strictMono (key : Fin n → α) (hkey : Function.Injective key) :
    StrictMono (key ∘ (rank key hkey).symm) := by
  intro i j hij
  exact (rank_lt_iff key hkey _ _).mp (by simpa only [Equiv.apply_symm_apply] using hij)

theorem rank_eq_iff (key : Fin n → α) (hkey : Function.Injective key)
    (σ : Equiv.Perm (Fin n)) :
    rank key hkey = σ ↔ StrictMono (key ∘ σ.symm) := by
  classical
  constructor
  · rintro rfl
    exact key_inverse_strictMono key hkey
  · intro hσ
    have hc : (Finset.univ.image key).card = n := by
      rw [Finset.card_image_of_injective _ hkey, Finset.card_univ, Fintype.card_fin]
    have hr := Finset.orderEmbOfFin_unique hc
      (fun i => Finset.mem_image.mpr ⟨(rank key hkey).symm i, Finset.mem_univ _, rfl⟩)
      (key_inverse_strictMono key hkey)
    have hs := Finset.orderEmbOfFin_unique hc
      (fun i => Finset.mem_image.mpr ⟨σ.symm i, Finset.mem_univ _, rfl⟩) hσ
    have he (i : Fin n) : (rank key hkey).symm i = σ.symm i := by
      exact hkey (congrFun (hr.trans hs.symm) i)
    apply Equiv.ext
    intro i
    have h := congrArg σ (he (rank key hkey i))
    simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using h.symm

end LeanSF.FiniteKeyRank
