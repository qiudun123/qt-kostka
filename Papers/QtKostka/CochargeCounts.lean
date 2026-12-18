module

public import Papers.QtKostka.PrincipalCauchy
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Div

/-!
# Removing the truncation from the Cauchy identity

Reduction modulo every positive power of X detects every coefficient.
Use a different quotient for each degree. No chosen finite truncation
appears in the resulting polynomial or counting formula.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Polynomial
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ}

/-- A polynomial identity follows from equality at the canonical variable of each truncation. -/
theorem eq_of_all_orders {p q : Polynomial ℚ}
    (h : ∀ d : ℕ, let I := Ideal.span {(X : Polynomial ℚ)^(d+1)}
      Ideal.Quotient.mk I p = Ideal.Quotient.mk I q) : p = q := by
  apply Polynomial.ext
  intro d
  have hd : (X : Polynomial ℚ)^(d+1) ∣ p - q := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact h d
  have he := (Polynomial.X_pow_dvd_iff.mp hd) d (Nat.lt_succ_self d)
  rwa [Polynomial.coeff_sub, sub_eq_zero] at he

/-- Equality of polynomials in z before taking any coefficient. -/
theorem degree_eq_cocharge_sum (μ : Nat.Partition n) (hα : IsWeakComposition n α) :
    degreeSeries μ α (X : Polynomial ℚ) =
      ∑ lam : Nat.Partition n, (kostkaCount lam α : Polynomial ℚ) *
        ∑ x : SYT lam, X ^ cocharge x := by
  apply eq_of_all_orders
  intro d
  let I := Ideal.span {(X : Polynomial ℚ)^(d+1)}
  let z := Ideal.Quotient.mk I X
  have hz : z^(d+1) = 0 := by
    rw [show z = Ideal.Quotient.mk I X from rfl, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  dsimp only
  simp only [degreeSeries, map_sum, map_mul, map_natCast, map_pow]
  exact degree_eq_cocharge_nil hz μ hα

/-- Coefficients of a sum of powers count the exact level. -/
theorem coeff_count_powers {A : Type*} [Fintype A] (f : A → ℕ) (d : ℕ) :
    (∑ a, (X : Polynomial ℚ) ^ f a).coeff d =
      ((Finset.univ.filter (fun a => f a = d)).card : ℚ) := by
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, eq_comm (a := d),
    ← Finset.sum_filter, Finset.sum_const, nsmul_one]

/-- The standard tableaux of one cocharge, with all their entries retained. -/
noncomputable def cochargeLevel (lam : Nat.Partition n) (d : ℕ) : Finset (SYT lam) :=
  Finset.univ.filter fun x => cocharge x = d

/-- The exact weighted count, with arbitrary zero parts in the input content. -/
theorem degree_card_cocharge (μ : Nat.Partition n) (hα : IsWeakComposition n α) (d : ℕ) :
    (Finset.univ.filter (fun w : ContentWords n α => fillingDegree μ w.val = d)).card =
      ∑ lam : Nat.Partition n, kostkaCount lam α * (cochargeLevel lam d).card := by
  have h := congrArg (fun p : Polynomial ℚ => p.coeff d) (degree_eq_cocharge_sum μ hα)
  rw [degreeSeries, coeff_count_powers, Polynomial.finsetSum_coeff] at h
  have he (c : ℕ) (p : Polynomial ℚ) : ((c : Polynomial ℚ) * p).coeff d = c * p.coeff d := by
    rw [← map_natCast (Polynomial.C : ℚ →+* Polynomial ℚ), Polynomial.coeff_C_mul]
  simp only [he, coeff_count_powers] at h
  unfold cochargeLevel
  exact_mod_cast h

end LeanSF.QtKostka
