module

public import SymmetricFunctions.JacobiTrudiPadding

/-! The padded reciprocal spectral row exponents are strictly increasing and recover the actual partition. -/

@[expose] public section

namespace LeanSF

def partitionSpectralExponent {n : ℕ} (μ : Nat.Partition n) (N : ℕ) (i : Fin N) : ℤ :=
  (i.val : ℤ) - (partitionPaddedRow μ i.val : ℤ)

theorem partitionSpectralExponent_strictMono {n : ℕ} (μ : Nat.Partition n) (N : ℕ) :
    StrictMono (partitionSpectralExponent μ N) := by
  intro i j hij
  have hi : i.val < j.val := hij
  have hr := partitionPaddedRow_antitone μ (Nat.le_of_lt hi)
  unfold partitionSpectralExponent
  omega

theorem partitionSpectralExponent_eq_imp {n N : ℕ} (μ ν : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) (hν : partitionLength ν ≤ N)
    (h : partitionSpectralExponent μ N = partitionSpectralExponent ν N) : μ = ν := by
  apply partitionPaddedRow_injective μ ν hμ hν
  intro i
  have hi := congrFun h i
  change (i.val : ℤ) - (partitionPaddedRow μ i.val : ℤ) =
    (i.val : ℤ) - (partitionPaddedRow ν i.val : ℤ) at hi
  omega

end LeanSF
