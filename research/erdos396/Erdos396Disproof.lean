import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Card

/-! # A finite counterexample to the carry-failure bound in Erdős 396 -/

-- H2 is copied from the merged Left to Solve reduction in PR #68115.
-- Note #350506 by scott-cmd11 identified a counterexample with a larger window.

namespace Erdos396Counterexample

open Finset
open scoped Classical

private abbrev term (t : ℕ) : ℕ := 3 * (t + 1) - 1

private def smooth (n : ℕ) : Bool :=
  n.primeFactorsList.all fun p => decide (p ≤ 10 ∨ p ^ 2 ≤ 2 * n)

private def good (n : ℕ) : Bool :=
  n.primeFactorsList.all fun p =>
    decide (p ≤ 10 ∨ p ≤ 2 * ((n / p) % p) ∨ p ^ 2 ≤ 2 * ((n / p) % p ^ 2))

private lemma smooth_iff (n : ℕ) (hn : n ≠ 0) :
    smooth n = true ↔ ∀ p : ℕ, p.Prime → 10 < p → p ∣ n → p ^ 2 ≤ 2 * n := by
  simp only [smooth, List.all_eq_true, decide_eq_true_eq, Nat.mem_primeFactorsList hn]
  constructor
  · intro h p hp hlarge hd
    exact (h p ⟨hp, hd⟩).resolve_left (Nat.not_le_of_gt hlarge)
  · intro h p hp
    by_cases hsmall : p ≤ 10
    · exact Or.inl hsmall
    · exact Or.inr (h p hp.1 (Nat.lt_of_not_le hsmall) hp.2)

private lemma carry_iff (n p : ℕ) (hn : n < 7032) (hp : 10 < p) :
    (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((n / p) % p ^ j)) ↔
      p ≤ 2 * ((n / p) % p) ∨ p ^ 2 ≤ 2 * ((n / p) % p ^ 2) := by
  constructor
  · rintro ⟨j, hj, hc⟩
    have hp0 : 0 < p := by omega
    have hq : n / p < 640 := by
      apply (Nat.div_lt_iff_lt_mul hp0).2
      have hm : 640 * 11 ≤ 640 * p := Nat.mul_le_mul_left 640 (by omega)
      omega
    have hjlt : j < 3 := by
      by_contra! h
      have hp3 : 11 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hpj : p ^ 3 ≤ p ^ j := Nat.pow_le_pow_right hp0 h
      have hmod := Nat.mod_le (n / p) (p ^ j)
      omega
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    · exact Or.inl (by simpa using hc)
    · exact Or.inr hc
  · rintro (h | h)
    · exact ⟨1, by decide, by simpa using h⟩
    · exact ⟨2, by decide, h⟩

private lemma good_iff (n : ℕ) (hn : n ≠ 0) (hlt : n < 7032) :
    good n = true ↔ ∀ p : ℕ, p.Prime → 10 < p → p ∣ n →
      ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((n / p) % p ^ j) := by
  simp only [good, List.all_eq_true, decide_eq_true_eq, Nat.mem_primeFactorsList hn]
  constructor
  · intro h p hp hlarge hd
    exact (carry_iff n p hlt hlarge).2
      ((h p ⟨hp, hd⟩).resolve_left (Nat.not_le_of_gt hlarge))
  · intro h p hp
    by_cases hsmall : p ≤ 10
    · exact Or.inl hsmall
    · have hlarge := Nat.lt_of_not_le hsmall
      exact Or.inr ((carry_iff n p hlt hlarge).1 (h p hp.1 hlarge hp.2))

private def smoothSet : Finset ℕ :=
  (range 2344).filter fun t => smooth (term t) = true

private def badSet : Finset ℕ :=
  smoothSet.filter fun t => good (term t) = false

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem counts : smoothSet.card = 651 ∧ badSet.card = 326 := by
  decide +kernel

private lemma smoothAt (t : ℕ) :
    (∀ p : ℕ, p.Prime → 10 < p → ∀ i : ℕ, i ≤ 0 → term t % p = i →
      p ^ 2 ≤ 2 * term t) ↔ smooth (term t) = true := by
  rw [smooth_iff _ (by unfold term; omega)]
  constructor
  · intro h p hp hlarge hd
    exact h p hp hlarge 0 (by omega) (Nat.mod_eq_zero_of_dvd hd)
  · intro h p hp hlarge i hi hmod
    exact h p hp hlarge (Nat.dvd_of_mod_eq_zero (hmod.trans (by omega)))

private lemma goodAt (t : ℕ) (ht : t < 2344) :
    (∀ p : ℕ, p.Prime → 10 < p → ∀ i : ℕ, i ≤ 0 → term t % p = i →
      ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((term t / p) % p ^ j)) ↔
        good (term t) = true := by
  rw [good_iff _ (by unfold term; omega) (by unfold term; omega)]
  constructor
  · intro h p hp hlarge hd
    exact h p hp hlarge 0 (by omega) (Nat.mod_eq_zero_of_dvd hd)
  · intro h p hp hlarge i hi hmod
    exact h p hp hlarge (Nat.dvd_of_mod_eq_zero (hmod.trans (by omega)))

theorem contradictsBound :
    let S := (range 2344).filter fun t =>
      ∀ p : ℕ, p.Prime → 10 < p → ∀ i : ℕ, i ≤ 0 → term t % p = i →
        p ^ 2 ≤ 2 * term t
    2 * (0 + 1) * (2344 / 10 + Nat.sqrt (3 * 2344) + 1) < S.card ∧
      S.card / 2 < (S.filter fun t =>
        ¬ ∀ p : ℕ, p.Prime → 10 < p → ∀ i : ℕ, i ≤ 0 → term t % p = i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((term t / p) % p ^ j)).card := by
  dsimp only
  let S := (range 2344).filter fun t =>
    ∀ p : ℕ, p.Prime → 10 < p → ∀ i : ℕ, i ≤ 0 → term t % p = i →
      p ^ 2 ≤ 2 * term t
  let bad := S.filter fun t =>
    ¬ ∀ p : ℕ, p.Prime → 10 < p → ∀ i : ℕ, i ≤ 0 → term t % p = i →
      ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((term t / p) % p ^ j)
  change 2 * (0 + 1) * (2344 / 10 + Nat.sqrt (3 * 2344) + 1) < S.card ∧
    S.card / 2 < bad.card
  have hS : S = smoothSet := by
    ext t
    simp only [S, smoothSet, mem_filter, smoothAt]
  have hbad : bad = badSet := by
    ext t
    simp only [bad, badSet, hS, mem_filter]
    by_cases ht : t ∈ smoothSet
    · have ht' : t < 2344 := mem_range.mp (mem_filter.mp ht).1
      rw [goodAt t ht']
      cases good (term t) <;> simp
    · simp [ht]
  have hsqrt : 83 = Nat.sqrt (3 * 2344) := Nat.eq_sqrt'.2 (by decide)
  rw [hS, hbad, counts.1, counts.2, ← hsqrt]
  decide

def H2 : Prop :=
  ∀ k B : ℕ, 2 ≤ B → 2 * k ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ T : ℕ,
      let S := (Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
          (M * (t + 1) - 1) % p = i → p ^ 2 ≤ 2 * (M * (t + 1) - 1))
      2 * (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < S.card →
      (S.filter (fun t => ¬ ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
        (M * (t + 1) - 1) % p = i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1) / p) % p ^ j))).card ≤ S.card / 2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem disproof : ¬ H2 := by
  intro h
  have hp3 : Nat.Prime 3 := by decide +kernel
  have hsmall : ∀ p : ℕ, p.Prime → p ∣ 3 → p ≤ 10 := by
    intro p hp hd
    rcases (Nat.dvd_prime hp3).mp hd with rfl | rfl
    · exact (hp.ne_one rfl).elim
    · decide
  have hcounts := contradictsBound
  have hbound := h 0 10 (by decide) (by decide) 3 (by decide) hsmall 2344 hcounts.1
  exact (Nat.not_le_of_gt hcounts.2) hbound

end Erdos396Counterexample

#print axioms Erdos396Counterexample.disproof
