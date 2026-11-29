import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A reciprocal-prime bound for Erdős 396 -/

namespace Erdos396PrimeBand

open Finset

/-- Two distinct primes above the square root of `N` cannot both divide
an integer in `[1,N]`. Count their multiples using that disjointness. -/
theorem sum_multiples_le (N : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ N < p ^ 2) :
    ∑ p ∈ P, N / p ≤ N := by
  let row (p : ℕ) := Icc 1 (N / p)
  have hrow (p : ℕ) : (row p).card = N / p := by
    simp [row, Nat.card_Icc]
  calc
    ∑ p ∈ P, N / p = (P.sigma row).card := by
      rw [card_sigma]
      simp only [hrow]
    _ ≤ (Icc 1 N).card := by
      refine card_le_card_of_injOn (fun x : Sigma fun _ : ℕ => ℕ => x.1 * x.2) ?_ ?_
      · rintro ⟨p, a⟩ hx
        obtain ⟨hp, ha⟩ := mem_sigma.mp hx
        obtain ⟨hap, han⟩ := mem_Icc.mp ha
        have hp0 := (hP p hp).1.pos
        exact mem_Icc.mpr ⟨Nat.mul_pos hp0 (by omega),
          (Nat.mul_le_mul_left p han).trans (Nat.mul_div_le N p)⟩
      · rintro ⟨p, a⟩ hx ⟨q, b⟩ hy heq
        obtain ⟨hp, ha⟩ := mem_sigma.mp hx
        obtain ⟨hq, hb⟩ := mem_sigma.mp hy
        obtain ⟨hpp, hpn⟩ := hP p hp
        obtain ⟨hqp, hqn⟩ := hP q hq
        obtain ⟨hbpos, hbn⟩ := mem_Icc.mp hb
        change 1 ≤ b at hbpos
        change b ≤ N / q at hbn
        change p * a = q * b at heq
        by_cases hpq : p = q
        · subst q
          have hab : a = b := Nat.eq_of_mul_eq_mul_left hpp.pos heq
          subst b
          rfl
        · have hdiv : p ∣ q * b := heq ▸ dvd_mul_right p a
          have hpb : p ∣ b := (hpp.dvd_mul.mp hdiv).resolve_left fun h =>
            hpq (((Nat.dvd_prime hqp).mp h).resolve_left hpp.ne_one)
          have hle : p ≤ b := Nat.le_of_dvd (by omega) hpb
          have hprod : q * p ≤ N :=
            (Nat.mul_le_mul_left q hle).trans
              ((Nat.mul_le_mul_left q hbn).trans (Nat.mul_div_le N q))
          rcases le_total p q with hpq' | hqp'
          · have hsq : p ^ 2 ≤ q * p := by simpa [pow_two] using Nat.mul_le_mul_right p hpq'
            exact (hpn.not_ge (hsq.trans hprod)).elim
          · have hsq : q ^ 2 ≤ q * p := by simpa [pow_two] using Nat.mul_le_mul_left q hqp'
            exact (hqn.not_ge (hsq.trans hprod)).elim
    _ = N := by simp

/-- A reciprocal-prime band above the square root has sum at most two. -/
theorem sum_reciprocals_le_two (N : ℕ) (hN : 0 < N) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ N ∧ N < p ^ 2) :
    ∑ p ∈ P, (1 : ℚ) / p ≤ 2 := by
  have hnq : 0 < (N : ℚ) := by exact_mod_cast hN
  have hcount := sum_multiples_le N P fun p hp => ⟨(hP p hp).1, (hP p hp).2.2⟩
  calc
    ∑ p ∈ P, (1 : ℚ) / p ≤ ∑ p ∈ P, 2 * ((N / p : ℕ) : ℚ) / N := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpp, hpn, _⟩ := hP p hp
      have hpq : 0 < (p : ℚ) := by exact_mod_cast hpp.pos
      have hquot : 1 ≤ N / p := Nat.div_pos hpn hpp.pos
      have hprod : p ≤ (N / p) * p := by
        simpa using Nat.mul_le_mul_right p hquot
      have hrem := Nat.mod_lt N hpp.pos
      have hsplit := Nat.div_add_mod' N p
      have hdouble : N ≤ (2 * (N / p)) * p := by
        rw [two_mul, Nat.add_mul]
        omega
      apply (div_le_div_iff₀ hpq hnq).2
      rw [one_mul]
      exact_mod_cast hdouble
    _ = 2 * (∑ p ∈ P, ((N / p : ℕ) : ℚ)) / N := by
      simp only [div_eq_mul_inv, mul_sum, sum_mul]
    _ ≤ 2 * N / N := by
      apply div_le_div_of_nonneg_right _ hnq.le
      apply mul_le_mul_of_nonneg_left _ (by decide)
      exact_mod_cast hcount
    _ = 2 := by field_simp [ne_of_gt hnq]

end Erdos396PrimeBand

#print axioms Erdos396PrimeBand.sum_reciprocals_le_two
