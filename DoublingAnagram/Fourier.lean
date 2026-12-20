/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoublingAnagram.Digits
public import DoublingAnagram.Chain
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs

/-! # Fourier identity for the doubling anagram count -/

@[expose] public section

namespace DoublingAnagram

/-- The integer one-digit term of `countDiff` agrees with `step` after casting to the reals. -/
theorem step_cast (a : Fin 2) (d : ℕ) (hd : d < 10) (v : Fin 9) :
    (((if (2 * d + a.val) % 10 = v.val then 1 else 0) - (if d = v.val then 1 else 0) : ℤ) : ℝ) =
      (step a ⟨d, hd⟩ v : ℝ) := by
  have e1 : (outDigit a ⟨d, hd⟩).val = (2 * d + a.val) % 10 := rfl
  have e2 : (⟨d, hd⟩ : Fin 10).val = d := rfl
  unfold step
  rw [e1, e2]
  split_ifs <;> norm_num

/-- Splitting the lowest digit off the phase of `countDiff`. -/
theorem phase_succ (k : ℕ) (a : Fin 2) (n : ℕ) (t : Fin 9 → ℝ) :
    ∑ v : Fin 9, t v * (countDiff (k + 1) a n v : ℝ) =
      theta t a ⟨n % 10, Nat.mod_lt _ (by norm_num)⟩ +
        ∑ v : Fin 9, t v * (countDiff k (n % 10 / 5) (n / 10) v : ℝ) := by
  rw [theta, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : countDiff (k + 1) a n v =
      ((if (2 * (n % 10) + a.val) % 10 = v.val then 1 else 0) -
        (if n % 10 = v.val then 1 else 0) : ℤ) + countDiff k (n % 10 / 5) (n / 10) v := rfl
  rw [h, Int.cast_add, mul_add, step_cast a (n % 10) (Nat.mod_lt _ (by norm_num)) v]

/-- A sum over `Fin 10` as a sum over `range 10`, reading the digit as `d % 10`. -/
theorem sum_fin_ten {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ d : Fin 10, f d = ∑ d ∈ Finset.range 10, f ⟨d % 10, Nat.mod_lt _ (by norm_num)⟩ := by
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun d _ => congrArg f (Fin.ext (Nat.mod_eq_of_lt d.isLt).symm)

/-- The summand of the exponential sum after splitting off the lowest digit `d`. -/
noncomputable def splitTerm (t : Fin 9 → ℝ) (a : Fin 2) (k d m : ℕ) : ℂ :=
  Complex.exp ((theta t a ⟨d % 10, Nat.mod_lt _ (by norm_num)⟩ : ℂ) * Complex.I) *
    Complex.exp (((∑ v : Fin 9, t v * (countDiff (k + 1) (d % 10 / 5) m v : ℝ) : ℝ) : ℂ) *
      Complex.I)

/-- The phase factor of `n` splits into the lowest digit factor and the factor of `n / 10`. -/
theorem exp_phase_succ (k : ℕ) (a : Fin 2) (n : ℕ) (t : Fin 9 → ℝ) :
    Complex.exp (((∑ v : Fin 9, t v * (countDiff (k + 1 + 1) a n v : ℝ) : ℝ) : ℂ) * Complex.I) =
      splitTerm t a k (n % 10) (n / 10) := by
  have hd : (⟨n % 10 % 10, Nat.mod_lt _ (by norm_num)⟩ : Fin 10) =
      ⟨n % 10, Nat.mod_lt _ (by norm_num)⟩ := Fin.ext (Nat.mod_mod n 10)
  rw [phase_succ (k + 1) a n t, Complex.ofReal_add, add_mul, Complex.exp_add, splitTerm, hd,
    Nat.mod_mod]

/-- The exponential sum over the numbers with `k + 1` digits and leading digit `1..4` is the
transfer chain scaled by `10 ^ (k + 1)`. -/
theorem sum_exp_countDiff (k : ℕ) (a : Fin 2) (t : Fin 9 → ℝ) :
    ∑ n ∈ Finset.Ico (10 ^ k) (5 * 10 ^ k),
        Complex.exp (((∑ v : Fin 9, t v * (countDiff (k + 1) a n v : ℝ) : ℝ) : ℂ) * Complex.I) =
      (10 : ℂ) ^ (k + 1) * chain t k a := by
  induction k generalizing a with
  | zero =>
    have h0 : ∀ n : ℕ,
        Complex.exp (((∑ v : Fin 9, t v * (countDiff (0 + 1) a n v : ℝ) : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((theta t a ⟨n % 10, Nat.mod_lt _ (by norm_num)⟩ : ℂ) * Complex.I) := by
      intro n
      rw [phase_succ 0 a n t]
      simp [countDiff]
    have h1 : ∑ d : Fin 10,
        (if 1 ≤ d.val ∧ d.val ≤ 4 then Complex.exp ((theta t a d : ℂ) * Complex.I) else 0) =
        ∑ d ∈ Finset.range 10, (if 1 ≤ d % 10 ∧ d % 10 ≤ 4 then
          Complex.exp ((theta t a ⟨d % 10, Nat.mod_lt _ (by norm_num)⟩ : ℂ) * Complex.I)
          else 0) :=
      sum_fin_ten _
    have h2 : (Finset.range 10).filter (fun d => 1 ≤ d % 10 ∧ d % 10 ≤ 4) =
        Finset.Ico (10 ^ 0) (5 * 10 ^ 0) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, pow_zero, mul_one]
      constructor <;> intro h <;> omega
    rw [Finset.sum_congr rfl fun n _ => h0 n, chain_zero]
    show _ = (10 : ℂ) ^ (0 + 1) * (1 / 10 * ∑ d : Fin 10,
      if 1 ≤ d.val ∧ d.val ≤ 4 then Complex.exp ((theta t a d : ℂ) * Complex.I) else 0)
    rw [h1, ← Finset.sum_filter, h2]
    ring
  | succ k ih =>
    have inner : ∀ d : ℕ, ∑ m ∈ Finset.Ico (10 ^ k) (5 * 10 ^ k), splitTerm t a k d m =
        Complex.exp ((theta t a ⟨d % 10, Nat.mod_lt _ (by norm_num)⟩ : ℂ) * Complex.I) *
          ((10 : ℂ) ^ (k + 1) * chain t k (carryOut ⟨d % 10, Nat.mod_lt _ (by norm_num)⟩)) := by
      intro d
      rw [← ih (carryOut ⟨d % 10, Nat.mod_lt _ (by norm_num)⟩), Finset.mul_sum]
      rfl
    have h1 : ∑ d : Fin 10, Complex.exp ((theta t a d : ℂ) * Complex.I) * chain t k (carryOut d) =
        ∑ d ∈ Finset.range 10,
          Complex.exp ((theta t a ⟨d % 10, Nat.mod_lt _ (by norm_num)⟩ : ℂ) * Complex.I) *
            chain t k (carryOut ⟨d % 10, Nat.mod_lt _ (by norm_num)⟩) :=
      sum_fin_ten _
    rw [Finset.sum_congr rfl fun n _ => exp_phase_succ k a n t, sum_Ico_digit k (splitTerm t a k),
      Finset.sum_congr rfl fun d _ => inner d, chain_succ]
    show _ = (10 : ℂ) ^ (k + 1 + 1) * (1 / 10 * ∑ d : Fin 10,
      Complex.exp ((theta t a d : ℂ) * Complex.I) * chain t k (carryOut d))
    rw [h1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring

/-- The integral of `exp (i x c)` over `[-π, π]` for an integer `c`. -/
theorem integral_exp_int (c : ℤ) :
    ∫ x in Set.Icc (-Real.pi) Real.pi, Complex.exp (((x * (c : ℝ) : ℝ) : ℂ) * Complex.I) =
      if c = 0 then 2 * (Real.pi : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])]
  have hx : ∀ x : ℝ, Complex.exp (((x * (c : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((c : ℂ) * Complex.I * (x : ℂ)) := by
    intro x
    congr 1
    push_cast
    ring
  simp_rw [hx]
  split_ifs with hc
  · subst hc
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero]
    rw [intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · have hc' : (c : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hc) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc']
    have h2 : Complex.exp ((c : ℂ) * Complex.I * (Real.pi : ℂ)) =
        Complex.exp ((c : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      have h3 : (c : ℂ) * Complex.I * (Real.pi : ℂ) =
          (c : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) + (c : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [h3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h2, sub_self, zero_div]

/-- Integral over the box of a product of one-variable functions. -/
theorem integral_box_prod (f : Fin 9 → ℝ → ℂ) :
    ∫ t in box, ∏ v, f v (t v) = ∏ v, ∫ x in Set.Icc (-Real.pi) Real.pi, f v x := by
  rw [box, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  exact MeasureTheory.integral_fintype_prod_eq_prod f

/-- The box integral of the phase of an integer vector `c` is `(2π)^9` times `[c = 0]`. -/
theorem integral_box_exp (c : Fin 9 → ℤ) :
    ∫ t in box, Complex.exp (((∑ v : Fin 9, t v * (c v : ℝ) : ℝ) : ℂ) * Complex.I) =
      (2 * (Real.pi : ℂ)) ^ 9 * if ∀ v, c v = 0 then 1 else 0 := by
  have h : ∀ t : Fin 9 → ℝ,
      Complex.exp (((∑ v : Fin 9, t v * (c v : ℝ) : ℝ) : ℂ) * Complex.I) =
        ∏ v, Complex.exp (((t v * (c v : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro t
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  have hp : ∫ t in box, ∏ v, Complex.exp (((t v * (c v : ℝ) : ℝ) : ℂ) * Complex.I) =
      ∏ v, ∫ x in Set.Icc (-Real.pi) Real.pi,
        Complex.exp (((x * (c v : ℝ) : ℝ) : ℂ) * Complex.I) :=
    integral_box_prod fun v x => Complex.exp (((x * (c v : ℝ) : ℝ) : ℂ) * Complex.I)
  simp_rw [h]
  rw [hp]
  simp only [integral_exp_int]
  split_ifs with hc
  · simp [hc]
  · rw [mul_zero]
    obtain ⟨v, hv⟩ := not_forall.mp hc
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

/-- The anagram count as an integral of the transfer chain over the box `[-π, π]^9`. -/
theorem anagramCount_eq_integral (k : ℕ) :
    (anagramCount (k + 1) : ℂ) =
      (10 : ℂ) ^ (k + 1) / (2 * (Real.pi : ℂ)) ^ 9 * ∫ t in box, chain t k 0 := by
  have hpi : (2 * (Real.pi : ℂ)) ^ 9 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hint : ∀ n ∈ Finset.Ico (10 ^ k) (5 * 10 ^ k), MeasureTheory.Integrable
      (fun t : Fin 9 → ℝ =>
        Complex.exp (((∑ v : Fin 9, t v * (countDiff (k + 1) 0 n v : ℝ) : ℝ) : ℂ) * Complex.I))
      (MeasureTheory.volume.restrict box) := by
    intro n _
    have hc : Continuous fun t : Fin 9 → ℝ =>
        Complex.exp (((∑ v : Fin 9, t v * (countDiff (k + 1) 0 n v : ℝ) : ℝ) : ℂ) * Complex.I) := by
      fun_prop
    exact ContinuousOn.integrableOn_compact hbox hc.continuousOn
  have hchain : ∀ t : Fin 9 → ℝ, (10 : ℂ) ^ (k + 1) * chain t k 0 =
      ∑ n ∈ Finset.Ico (10 ^ k) (5 * 10 ^ k),
        Complex.exp (((∑ v : Fin 9, t v * (countDiff (k + 1) 0 n v : ℝ) : ℝ) : ℂ) * Complex.I) :=
    fun t => (sum_exp_countDiff k 0 t).symm
  have hn : ∀ n : ℕ, ∫ t in box,
      Complex.exp (((∑ v : Fin 9, t v * (countDiff (k + 1) 0 n v : ℝ) : ℝ) : ℂ) * Complex.I) =
        (2 * (Real.pi : ℂ)) ^ 9 *
          if ∀ v : Fin 9, countDiff (k + 1) 0 n (v : ℕ) = 0 then 1 else 0 :=
    fun n => integral_box_exp fun v => countDiff (k + 1) 0 n v
  have hsum : ∫ t in box, (10 : ℂ) ^ (k + 1) * chain t k 0 =
      (2 * (Real.pi : ℂ)) ^ 9 * (anagramCount (k + 1) : ℂ) := by
    simp_rw [hchain]
    rw [MeasureTheory.integral_finsetSum _ hint, Finset.sum_congr rfl fun n _ => hn n,
      ← Finset.mul_sum, anagramCount_eq_card, Finset.natCast_card_filter]
  rw [MeasureTheory.integral_const_mul] at hsum
  rw [div_mul_eq_mul_div, eq_div_iff hpi, hsum]
  ring

end DoublingAnagram
