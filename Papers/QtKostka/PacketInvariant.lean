module

public import Papers.QtKostka.OrbitTerms

/-!
# Block invariance of polynomial certificates

Internal adjacent transpositions act on exponent positions. A
certificate lists polynomials in short packets, each stable under
the block generators.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ} {L : List (OrbitTerm n)}

/-- Interchange the two exponents, leaving the binary coefficient unchanged. -/
def swappedTerm (i : Fin (n-1)) (p : OrbitTerm n) : OrbitTerm n :=
  (p.1 ∘ positionSwap i,p.2)

/-- Value of a permuted term. -/
theorem orbitTerm_adjacent (μ : Nat.Partition n) (i : Fin (n-1)) (p : OrbitTerm n)
    (T : StandardWord n) :
    orbitTerm μ p (adjacentWord i T) = orbitTerm μ (swappedTerm i p) T := by
  simp only [orbitTerm,adjacentWord,Pi.smul_apply,coloredMonomial_switch,swappedTerm]

/-- Evaluation commutes with the adjacent swap. -/
theorem orbitList_adjacent (μ : Nat.Partition n) (i : Fin (n-1)) (L : List (OrbitTerm n))
    (T : StandardWord n) :
    orbitList μ L (adjacentWord i T) = orbitList μ (L.map (swappedTerm i)) T := by
  induction L with
  | nil => simp [orbitList]
  | cons p l ih =>
    rw [List.map_cons]
    change (orbitTerm μ p + orbitList μ l) (adjacentWord i T) =
      (orbitTerm μ (swappedTerm i p) + orbitList μ (l.map (swappedTerm i))) T
    rw [Pi.add_apply,Pi.add_apply,orbitTerm_adjacent,ih]

/-- Check the degree and invariance of a packet of terms. -/
def Packet (α : Fin k → ℕ) (s : ℕ) (L : List (OrbitTerm n)) : Prop :=
  (∀ p ∈ L, exponentSum p.1 ≤ s) ∧
    ∀ i : Fin (n-1), Internal α i → (L.map (swappedTerm i)).Perm L

/-- Each packet gives an invariant polynomial at the specified cutoff. -/
theorem Packet.invariant {s : ℕ} (h : Packet α s L) (μ : Nat.Partition n) :
    orbitList μ L ∈ invariantPolynomials μ s α := by
  refine mem_blockInvariants.mpr ⟨orbitList_mem μ L h.1,?_⟩
  intro i hi
  apply (fillingOperator_fixed_iff _ _ _ _).mpr
  intro T
  rw [orbitList_adjacent,orbitList,orbitList,((h.2 i hi).map (orbitTerm μ)).sum_eq]

/-- The same bound and invariance are preserved on concatenating the packets. -/
theorem Packet.join {s : ℕ} (G : List (List (OrbitTerm n))) (h : ∀ L ∈ G, Packet α s L) :
    Packet α s G.flatten := by
  constructor
  · intro p hp
    obtain ⟨L,hL,he⟩ := List.mem_flatten.mp hp
    exact (h L hL).1 p he
  · intro i hi
    induction G with
    | nil => simp
    | cons l g ih =>
      rw [List.flatten_cons,List.map_append]
      exact ((h l List.mem_cons_self).2 i hi).append
        (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

end LeanSF.QtKostka
