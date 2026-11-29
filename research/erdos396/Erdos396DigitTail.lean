import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Digit-tail and sampling bounds for Erdős 396 -/

-- Independent checker derivation for the digit-tail estimate in desk note #360835.

namespace Erdos396DigitTail

open Finset

/-- The number of length-`N` words with at most `ell` marked digits,
with alphabet sizes `large` and `small` for the two types of digits. -/
def tailCount (large small N ell : ℕ) : ℕ :=
  ∑ j ∈ range (ell + 1), N.choose j * large ^ j * small ^ (N - j)

/-- The binomial bound obtained by weighting each marked digit by one third. -/
theorem scaled_tail (large small N ell : ℕ) (hell : ell ≤ N) :
    3 ^ N * tailCount large small N ell ≤
      3 ^ ell * (large + 3 * small) ^ N := by
  let term (j : ℕ) : ℕ := large ^ j * (3 * small) ^ (N - j) * N.choose j
  calc
    3 ^ N * tailCount large small N ell =
        ∑ j ∈ range (ell + 1), 3 ^ N * (N.choose j * large ^ j * small ^ (N - j)) := by
      rw [tailCount, mul_sum]
    _ ≤ ∑ j ∈ range (ell + 1), 3 ^ ell * term j := by
      apply sum_le_sum
      intro j hj
      have hjell : j ≤ ell := Nat.le_of_lt_succ (mem_range.mp hj)
      have hjN : j ≤ N := hjell.trans hell
      have split : (3 : ℕ) ^ N = 3 ^ j * 3 ^ (N - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hjN]
      calc
        _ = 3 ^ j * term j := by
          rw [split]
          simp only [term, mul_pow]
          simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ 3 ^ ell * term j :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hjell)
    _ ≤ 3 ^ ell * (large + 3 * small) ^ N := by
      rw [← mul_sum, add_pow]
      apply Nat.mul_le_mul_left
      apply sum_le_sum_of_subset
      intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hell))

/-- If at least one third of the alphabet is marked, this bounds the
tail probability by `3^ell * (7/9)^N`, with denominators cleared. -/
theorem uniform_tail (large small N ell : ℕ)
    (hmark : small ≤ 2 * large) (hell : ell ≤ N) :
    9 ^ N * tailCount large small N ell ≤
      3 ^ ell * (7 ^ N * (large + small) ^ N) := by
  have hbase : 3 * (large + 3 * small) ≤ 7 * (large + small) := by omega
  calc
    9 ^ N * tailCount large small N ell =
        3 ^ N * (3 ^ N * tailCount large small N ell) := by
      rw [← mul_assoc, ← mul_pow]
      rfl
    _ ≤ 3 ^ N * (3 ^ ell * (large + 3 * small) ^ N) :=
      Nat.mul_le_mul_left _ (scaled_tail large small N ell hell)
    _ = 3 ^ ell * (3 * (large + 3 * small)) ^ N := by
      rw [mul_pow]
      simp only [mul_comm, mul_left_comm]
    _ ≤ 3 ^ ell * (7 * (large + small)) ^ N :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase N)
    _ = 3 ^ ell * (7 ^ N * (large + small) ^ N) := by rw [mul_pow]

/-- Fixing the low digit leaves `J - 1` trials. This bound accounts for
that lost trial and the floor in the cutoff `J / 8`. -/
theorem geometric_bound (J : ℕ) (hJ : 16 ≤ J) :
    (3 : ℚ) ^ (J / 8) * (7 / 9) ^ (J - 1) ≤ (11 / 12) ^ J := by
  let a := J / 8
  let r := J % 8
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hsplit : 8 * a + r = J := by dsimp [a, r]; omega
  have hs : J - 1 + 1 = J := by omega
  have hfirst : (7 / 9 : ℚ) ^ (J - 1) = (9 / 7) * (7 / 9) ^ J := by
    conv_rhs => rw [← hs, pow_succ]
    ring
  have hfactor : (7 / 9 : ℚ) ^ J = (11 / 12) ^ J * (28 / 33) ^ J := by
    rw [← mul_pow]
    norm_num
  have hgroup : (3 : ℚ) ^ a * (28 / 33) ^ J =
      (3 * (28 / 33) ^ 8) ^ a * (28 / 33) ^ r := by
    rw [← hsplit, pow_add, pow_mul, mul_pow, mul_assoc]
  have hblock : (3 * (28 / 33) ^ 8 : ℚ) ^ a ≤ (5 / 6) ^ 2 :=
    (pow_le_pow_left₀ (by norm_num) (show (3 * (28 / 33) ^ 8 : ℚ) ≤ 5 / 6 by
      norm_num) a).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) ha)
  have hrest : (28 / 33 : ℚ) ^ r ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hproduct : (3 * (28 / 33) ^ 8 : ℚ) ^ a * (28 / 33) ^ r ≤ (5 / 6) ^ 2 * 1 :=
    mul_le_mul hblock hrest (pow_nonneg (by norm_num) _) (by norm_num)
  have hratio : (9 / 7 : ℚ) * ((3 * (28 / 33) ^ 8) ^ a * (28 / 33) ^ r) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hproduct (by norm_num)).trans (by norm_num)
  calc
    (3 : ℚ) ^ (J / 8) * (7 / 9) ^ (J - 1) =
        (11 / 12) ^ J * ((9 / 7) * ((3 * (28 / 33) ^ 8) ^ a * (28 / 33) ^ r)) := by
      rw [hfirst, hfactor, ← hgroup]
      change (3 : ℚ) ^ a * ((9 / 7) * ((11 / 12) ^ J * (28 / 33) ^ J)) = _
      ring
    _ ≤ (11 / 12) ^ J * 1 := mul_le_mul_of_nonneg_left hratio (pow_nonneg (by norm_num) _)
    _ = (11 / 12) ^ J := mul_one _

/-- The fraction of words with too few marked digits after the low digit
has been fixed. The bound applies to each simple root modulo a prime. -/
theorem conditional_tail (large small J : ℕ) (hsize : 0 < large + small)
    (hmark : small ≤ 2 * large) (hJ : 16 ≤ J) :
    (tailCount large small (J - 1) (J / 8) : ℚ) / ((large : ℚ) + small) ^ (J - 1) ≤
      (11 / 12) ^ J := by
  let N := J - 1
  let ell := J / 8
  have hell : ell ≤ N := by dsimp [ell, N]; omega
  have hnat := uniform_tail large small N ell hmark hell
  have hcast : (9 : ℚ) ^ N * (tailCount large small N ell : ℚ) ≤
      3 ^ ell * (7 ^ N * ((large : ℚ) + small) ^ N) := by exact_mod_cast hnat
  have hsizeQ : 0 < (large : ℚ) + small := by exact_mod_cast hsize
  have h9 : 0 < (9 : ℚ) ^ N := pow_pos (by norm_num) _
  have hratio : (7 / 9 : ℚ) ^ N * 9 ^ N = 7 ^ N := by
    rw [← mul_pow]
    norm_num
  calc
    (tailCount large small N ell : ℚ) / ((large : ℚ) + small) ^ N ≤
        3 ^ ell * (7 / 9) ^ N := by
      apply (div_le_iff₀ (pow_pos hsizeQ _)).2
      have hmul : (9 : ℚ) ^ N * (tailCount large small N ell : ℚ) ≤
          9 ^ N * (3 ^ ell * (7 / 9) ^ N * ((large : ℚ) + small) ^ N) := by
        calc
          _ ≤ 3 ^ ell * (7 ^ N * ((large : ℚ) + small) ^ N) := hcast
          _ = _ := by
            rw [← hratio]
            ring
      exact (mul_le_mul_iff_right₀ h9).mp hmul
    _ ≤ (11 / 12) ^ J := geometric_bound J hJ

private lemma count_one_residue (U m a : ℕ) (hm : 0 < m) :
    ((Ico U (2 * U)).filter fun v => v % m = a).card ≤ U / m + 1 := by
  rw [← card_range (U / m + 1)]
  refine card_le_card_of_injOn (fun v => (v - U) / m) ?_ ?_
  · intro v hv
    have hU := (mem_Ico.mp (mem_filter.mp hv).1).2
    have hdiv := Nat.div_le_div_right (show v - U ≤ U by omega) (c := m)
    exact mem_range.mpr (Nat.lt_succ_of_le hdiv)
  · intro x hx y hy hquot
    obtain ⟨hxI, hxR⟩ := mem_filter.mp hx
    obtain ⟨hyI, hyR⟩ := mem_filter.mp hy
    have hxU := (mem_Ico.mp hxI).1
    have hyU := (mem_Ico.mp hyI).1
    have hxadd := Nat.div_add_mod (x - U) m
    have hyadd := Nat.div_add_mod (y - U) m
    change (x - U) / m = (y - U) / m at hquot
    rw [← hquot] at hyadd
    have hxlt := Nat.mod_lt (x - U) hm
    have hylt := Nat.mod_lt (y - U) hm
    have hmod : x ≡ y [MOD m] := hxR.trans hyR.symm
    rcases le_total x y with hxy | hyx
    · by_contra hne
      have hdvd := (Nat.modEq_iff_dvd' hxy).mp hmod
      have hle := Nat.le_of_dvd (show 0 < y - x by omega) hdvd
      omega
    · by_contra hne
      have hdvd := (Nat.modEq_iff_dvd' hyx).mp hmod.symm
      have hle := Nat.le_of_dvd (show 0 < x - y by omega) hdvd
      omega

/-- Each residue class contributes at most one point per full block of
length `m`, plus one for the remaining part of the sample interval. -/
theorem count_residues (U m : ℕ) (hm : 0 < m) (A : Finset ℕ) :
    ((Ico U (2 * U)).filter fun v => v % m ∈ A).card ≤ A.card * (U / m + 1) := by
  let row (a : ℕ) := (Ico U (2 * U)).filter fun v => v % m = a
  have hsub : ((Ico U (2 * U)).filter fun v => v % m ∈ A) ⊆ A.biUnion row := by
    intro v hv
    obtain ⟨hinterval, hclass⟩ := mem_filter.mp hv
    exact mem_biUnion.mpr ⟨v % m, hclass, mem_filter.mpr ⟨hinterval, rfl⟩⟩
  calc
    _ ≤ (A.biUnion row).card := card_le_card hsub
    _ ≤ ∑ a ∈ A, (row a).card := card_biUnion_le
    _ ≤ ∑ _a ∈ A, (U / m + 1) :=
      sum_le_sum fun a _ => count_one_residue U m a hm
    _ = A.card * (U / m + 1) := by simp

/-- A Lean witness for Erdős 396 cannot fall below the length of the
descending window, because the central binomial coefficient is positive. -/
theorem valid_window_of_dvd {k n : ℕ} (h : n.descFactorial (k + 1) ∣ n.centralBinom) :
    k < n := by
  by_contra! hkn
  rw [Nat.descFactorial_of_lt (Nat.lt_succ_of_le hkn), zero_dvd_iff] at h
  exact (Nat.centralBinom_pos n).ne' h

end Erdos396DigitTail

#print axioms Erdos396DigitTail.uniform_tail
#print axioms Erdos396DigitTail.geometric_bound
#print axioms Erdos396DigitTail.conditional_tail
#print axioms Erdos396DigitTail.count_residues
#print axioms Erdos396DigitTail.valid_window_of_dvd
