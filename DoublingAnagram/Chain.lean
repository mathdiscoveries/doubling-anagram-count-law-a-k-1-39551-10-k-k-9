/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoublingAnagram.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! # The carry chain transfer operator for `DoublingAnagram`

Doubling a number digit by digit is a two-state chain: the carry into a position is `0` or
`1`, and a position holding the digit `d` passes the carry `d / 5` on. Attaching the phase
`exp (i θ)` to each position, where `θ` pairs a frequency `t ∈ ℝ⁹` with the change in the digit
counts, turns the count of anagram doubles into an integral of powers of a `2 × 2` operator.
-/

@[expose] public section

namespace DoublingAnagram

/-- The phase picked up at a position holding the digit `d` with incoming carry `a`: the
frequency `t` paired with the change `step a d` in the digit counts. -/
noncomputable def theta (t : Fin 9 → ℝ) (a : Fin 2) (d : Fin 10) : ℝ :=
  ∑ v : Fin 9, t v * (step a d v : ℝ)

/-- One step of the carry chain transfer operator on `ℂ²`. -/
noncomputable def transfer (t : Fin 9 → ℝ) (x : Fin 2 → ℂ) : Fin 2 → ℂ := fun a =>
  1 / 10 * ∑ d : Fin 10, Complex.exp ((theta t a d : ℂ) * Complex.I) * x (carryOut d)

/-- The start vector of the chain: the leading digit runs over `1, 2, 3, 4`, and no carry
leaves it. -/
noncomputable def initVec (t : Fin 9 → ℝ) : Fin 2 → ℂ := fun a =>
  1 / 10 * ∑ d : Fin 10,
    if 1 ≤ d.val ∧ d.val ≤ 4 then Complex.exp ((theta t a d : ℂ) * Complex.I) else 0

/-- The start vector after `k` transfer steps. -/
noncomputable def chain (t : Fin 9 → ℝ) (k : ℕ) : Fin 2 → ℂ :=
  (transfer t)^[k] (initVec t)

/-- The frequency box `[-π, π]⁹`. -/
noncomputable def box : Set (Fin 9 → ℝ) := Set.univ.pi fun _ => Set.Icc (-Real.pi) Real.pi

theorem chain_zero (t : Fin 9 → ℝ) : chain t 0 = initVec t := rfl

theorem chain_succ (t : Fin 9 → ℝ) (k : ℕ) : chain t (k + 1) = transfer t (chain t k) := by
  simp only [chain, Function.iterate_succ_apply']

/-- The transfer operator is additive. -/
theorem transfer_add (t : Fin 9 → ℝ) (x y : Fin 2 → ℂ) :
    transfer t (x + y) = transfer t x + transfer t y := by
  funext a
  simp only [transfer, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The transfer operator commutes with subtraction. -/
theorem transfer_sub (t : Fin 9 → ℝ) (x y : Fin 2 → ℂ) :
    transfer t (x - y) = transfer t x - transfer t y := by
  funext a
  simp only [transfer, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- The transfer operator commutes with scalars. -/
theorem transfer_smul (t : Fin 9 → ℝ) (c : ℂ) (x : Fin 2 → ℂ) :
    transfer t (c • x) = c • transfer t x := by
  funext a
  simp only [transfer, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- The transfer operator does not increase the sup norm. -/
theorem norm_transfer_le (t : Fin 9 → ℝ) (x : Fin 2 → ℂ) : ‖transfer t x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro a
  have h : ∀ d : Fin 10,
      ‖Complex.exp ((theta t a d : ℂ) * Complex.I) * x (carryOut d)‖ ≤ ‖x‖ := by
    intro d
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_le_pi_norm x _
  have h1 : ‖transfer t x a‖ =
      1 / 10 * ‖∑ d : Fin 10, Complex.exp ((theta t a d : ℂ) * Complex.I) * x (carryOut d)‖ := by
    simp only [transfer, norm_mul]
    norm_num
  rw [h1]
  have h2 : ‖∑ d : Fin 10, Complex.exp ((theta t a d : ℂ) * Complex.I) * x (carryOut d)‖ ≤
      ∑ _d : Fin 10, ‖x‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => h d)
  have h3 : ∑ _d : Fin 10, ‖x‖ = 10 * ‖x‖ := by simp
  linarith

/-- Iterating the transfer operator does not increase the sup norm. -/
theorem norm_iterate_transfer_le (t : Fin 9 → ℝ) (k : ℕ) (x : Fin 2 → ℂ) :
    ‖(transfer t)^[k] x‖ ≤ ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (norm_transfer_le t _).trans ih

/-- The phase is homogeneous in the frequency. -/
theorem theta_div (s : Fin 9 → ℝ) (r : ℝ) (a : Fin 2) (d : Fin 10) :
    theta (fun i => s i / r) a d = theta s a d / r := by
  simp only [theta, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

/-- The phase is continuous in the frequency. -/
theorem continuous_theta (a : Fin 2) (d : Fin 10) :
    Continuous fun t : Fin 9 → ℝ => theta t a d := by
  unfold theta
  fun_prop

/-- Each coordinate of the chain is continuous in the frequency. -/
theorem continuous_chain (k : ℕ) (a : Fin 2) : Continuous fun t : Fin 9 → ℝ => chain t k a := by
  induction k generalizing a with
  | zero =>
    simp only [chain_zero, initVec]
    refine continuous_const.mul (continuous_finsetSum _ fun d _ => ?_)
    have := continuous_theta a d
    split_ifs
    · fun_prop
    · exact continuous_const
  | succ k ih =>
    simp only [chain_succ, transfer]
    have := continuous_theta
    fun_prop

end DoublingAnagram
