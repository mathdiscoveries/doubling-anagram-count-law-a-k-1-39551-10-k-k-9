/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoublingAnagram.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Digit bridge for `DoublingAnagram` -/

@[expose] public section

namespace DoublingAnagram

/-- Digit-count difference accumulated over the `k` lowest positions of `n` when doubling
with incoming carry `a`: at each position the digit `(2 d + a) % 10` of the double is counted
`+1` and the digit `d` of `n` is counted `-1`; the next carry is `d / 5`. -/
def countDiff : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _ => 0
  | k + 1, a, n, v =>
      ((if (2 * (n % 10) + a) % 10 = v then 1 else 0) - (if n % 10 = v then 1 else 0) : ℤ) +
        countDiff k (n % 10 / 5) (n / 10) v

/-- The `k` lowest base-10 digits of `n`, least significant first, zero-padded. -/
def digitsLen : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => n % 10 :: digitsLen k (n / 10)

/-- Every entry of `digitsLen k n` is a base-10 digit. -/
theorem lt_ten_of_mem_digitsLen : ∀ {k n x : ℕ}, x ∈ digitsLen k n → x < 10
  | 0, _, _, h => by simp [digitsLen] at h
  | k + 1, n, x, h => by
    simp only [digitsLen, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.mod_lt _ (by norm_num)
    · exact lt_ten_of_mem_digitsLen h

/-- The ten digit counts of `digitsLen k n` add up to `k`. -/
theorem sum_count_digitsLen : ∀ (k n : ℕ),
    ∑ v ∈ Finset.range 10, (digitsLen k n).count v = k
  | 0, _ => by simp [digitsLen]
  | k + 1, n => by
    have hmod : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
    simp only [digitsLen, List.count_cons, beq_iff_eq, Finset.sum_add_distrib,
      sum_count_digitsLen k, Finset.sum_ite_eq, Finset.mem_range, hmod, ite_true]

/-- `countDiff` is the difference of the digit counts of `2 n + a` and of `n` over `k`
positions. -/
theorem countDiff_eq : ∀ (k a n v : ℕ), a ≤ 1 →
    countDiff k a n v = ((digitsLen k (2 * n + a)).count v : ℤ) - (digitsLen k n).count v
  | 0, a, n, v, _ => by simp [countDiff, digitsLen]
  | k + 1, a, n, v, ha => by
    have h1 : (2 * n + a) % 10 = (2 * (n % 10) + a) % 10 := by omega
    have h2 : (2 * n + a) / 10 = 2 * (n / 10) + n % 10 / 5 := by omega
    rw [countDiff, countDiff_eq k (n % 10 / 5) (n / 10) v (by omega)]
    simp only [digitsLen, List.count_cons, beq_iff_eq, h1, h2]
    push_cast
    ring

/-- For `10 ^ k ≤ n < 10 ^ (k + 1)`, the base-10 digit list of `n` is `digitsLen (k + 1) n`. -/
theorem digits_eq_digitsLen : ∀ (k n : ℕ), 10 ^ k ≤ n → n < 10 ^ (k + 1) →
    Nat.digits 10 n = digitsLen (k + 1) n
  | 0, n, h1, h2 => by
    simp only [pow_zero, zero_add, pow_one] at h1 h2
    rw [Nat.digits_of_lt 10 n (by omega) h2]
    simp [digitsLen, Nat.mod_eq_of_lt h2]
  | k + 1, n, h1, h2 => by
    have hp : 10 ^ (k + 1) = 10 ^ k * 10 := pow_succ 10 k
    have hp2 : 10 ^ (k + 1 + 1) = 10 ^ k * 10 * 10 := by rw [pow_succ, pow_succ]
    rw [Nat.digits_def' (by norm_num) (by omega),
      digits_eq_digitsLen k (n / 10) (by omega) (by omega)]
    rfl

/-- Two digit lists of the same length agreeing in the counts of `0, ..., 8` are
permutations of each other. -/
theorem perm_digitsLen_of_count (k m n : ℕ)
    (h : ∀ v < 9, (digitsLen k m).count v = (digitsLen k n).count v) :
    (digitsLen k m).Perm (digitsLen k n) := by
  rw [List.perm_iff_count]
  intro v
  rcases lt_trichotomy v 9 with hv | rfl | hv
  · exact h v hv
  · have hm := sum_count_digitsLen k m
    have hn := sum_count_digitsLen k n
    rw [Finset.sum_range_succ] at hm hn
    have h9 : ∑ v ∈ Finset.range 9, (digitsLen k m).count v =
        ∑ v ∈ Finset.range 9, (digitsLen k n).count v :=
      Finset.sum_congr rfl fun v hv => h v (Finset.mem_range.mp hv)
    omega
  · have hm : v ∉ digitsLen k m := fun hmem => by
      have := lt_ten_of_mem_digitsLen hmem
      omega
    have hn : v ∉ digitsLen k n := fun hmem => by
      have := lt_ten_of_mem_digitsLen hmem
      omega
    rw [List.count_eq_zero.2 hm, List.count_eq_zero.2 hn]

/-- The anagram count as a count of `(k+1)`-digit `n` with leading digit `1..4` whose
digit-count differences vanish for the digit values `0..8`. -/
theorem anagramCount_eq_card (k : ℕ) :
    anagramCount (k + 1) = ((Finset.Ico (10 ^ k) (5 * 10 ^ k)).filter
      fun n => ∀ v : Fin 9, countDiff (k + 1) 0 n (v : ℕ) = 0).card := by
  unfold anagramCount
  rw [Nat.add_sub_cancel]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico]
  have hp : 10 ^ (k + 1) = 10 ^ k * 10 := pow_succ 10 k
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, hperm⟩
    refine ⟨⟨h1, by omega⟩, fun v => ?_⟩
    rw [countDiff_eq _ _ _ _ (by norm_num), add_zero,
      ← digits_eq_digitsLen k (2 * n) (by omega) h3, ← digits_eq_digitsLen k n h1 h2,
      hperm.count_eq, sub_self]
  · rintro ⟨⟨h1, h2⟩, hv⟩
    refine ⟨⟨h1, by omega⟩, by omega, ?_⟩
    rw [digits_eq_digitsLen k (2 * n) (by omega) (by omega),
      digits_eq_digitsLen k n h1 (by omega)]
    refine perm_digitsLen_of_count _ _ _ fun v hv9 => ?_
    have : countDiff (k + 1) 0 n v = 0 := hv ⟨v, hv9⟩
    rw [countDiff_eq _ _ _ _ (by norm_num), add_zero] at this
    omega

/-- Splitting off the lowest digit of the numbers with `k + 2` digits and leading digit
`1..4`. -/
theorem sum_Ico_digit {M : Type*} [AddCommMonoid M] (k : ℕ) (g : ℕ → ℕ → M) :
    ∑ n ∈ Finset.Ico (10 ^ (k + 1)) (5 * 10 ^ (k + 1)), g (n % 10) (n / 10) =
      ∑ d ∈ Finset.range 10, ∑ m ∈ Finset.Ico (10 ^ k) (5 * 10 ^ k), g d m := by
  rw [← Finset.sum_product']
  have hp : 10 ^ (k + 1) = 10 ^ k * 10 := pow_succ 10 k
  refine Finset.sum_nbij' (fun n => (n % 10, n / 10)) (fun p => 10 * p.2 + p.1) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Ico, Finset.mem_product, Finset.mem_range] at hn ⊢
    omega
  · intro p hp'
    simp only [Finset.mem_Ico, Finset.mem_product, Finset.mem_range] at hp' ⊢
    omega
  · intro n _
    simp only
    omega
  · intro p hp'
    simp only [Finset.mem_product, Finset.mem_range] at hp'
    ext <;> simp only <;> omega
  · intro n _
    rfl

end DoublingAnagram
