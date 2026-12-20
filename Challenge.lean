/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Challenge: Doubling-Anagram Count Law -/

@[expose] public section

namespace DoublingAnagram

/-- `A(k)`: the number of `k`-digit `n` (base 10, nonzero leading digit) such that `2n` is
again a `k`-digit number whose digit list is a rearrangement of the digit list of `n`. -/
def anagramCount (k : ℕ) : ℕ :=
  ((Finset.Ico (10 ^ (k - 1)) (10 ^ k)).filter fun n =>
    2 * n < 10 ^ k ∧ (Nat.digits 10 (2 * n)).Perm (Nat.digits 10 n)).card

/-- The limiting constant `(2/5) (2π)^(-9/2) (1600000000000/8613)^(1/2)`. -/
noncomputable def limitConstant : ℝ :=
  2 / 5 * (2 * Real.pi) ^ (-((9 : ℝ) / 2)) * Real.sqrt (1600000000000 / 8613)

/-- Carry out of doubling the digit `d` (for either incoming carry): `1` iff `d ≥ 5`. -/
def carryOut (d : Fin 10) : Fin 2 := ⟨d.val / 5, Nat.div_lt_of_lt_mul d.isLt⟩

/-- The digit of `2n` at a position where `n` has digit `d` and the incoming carry is `a`. -/
def outDigit (a : Fin 2) (d : Fin 10) : Fin 10 :=
  ⟨(2 * d.val + a.val) % 10, Nat.mod_lt _ (Nat.succ_pos 9)⟩

/-- Contribution of one position to the vector (digit counts of `2n`) - (digit counts of
`n`), recorded for the digit values `v = 0, ..., 8` (the count of `9` is then determined). -/
def step (a : Fin 2) (d : Fin 10) (v : Fin 9) : ℚ :=
  (if (outDigit a d).val = v.val then 1 else 0) - (if d.val = v.val then 1 else 0)

/-- Long-run covariance matrix `Γ₀ + Γ₁ + Γ₁ᵀ` of the digit-count difference per position,
for the doubling carry chain: digits are independent and uniform on `{0, ..., 9}`, the carry
into a position is `carryOut` of the previous digit (so it is uniform on `{0, 1}`), `Γ₀` is
the second-moment matrix of `step` at one position and `Γ₁` the cross second-moment matrix
of `step` at two consecutive positions; `step` has mean zero and non-adjacent positions are
independent. -/
def covMatrix : Matrix (Fin 9) (Fin 9) ℚ := fun i j =>
  1 / 20 * ∑ a : Fin 2, ∑ d : Fin 10, step a d i * step a d j +
    1 / 200 * ∑ a : Fin 2, ∑ d : Fin 10, ∑ e : Fin 10,
      (step a d i * step (carryOut d) e j + step a d j * step (carryOut d) e i)

/-- Claim C0. As `k → ∞`, `A(k) k^(9/2) / 10^k` tends to `limitConstant`, which satisfies
`1.39551 < limitConstant < 1.39552`. -/
theorem anagramCount_asymptotic :
    Filter.Tendsto
      (fun k : ℕ => (anagramCount k : ℝ) * (k : ℝ) ^ ((9 : ℝ) / 2) / (10 : ℝ) ^ k)
      Filter.atTop (nhds limitConstant) ∧
    1.39551 < limitConstant ∧ limitConstant < 1.39552 := by
  sorry

/-- Claim C2 (covariance determinant): the long-run covariance matrix of the doubling carry
chain has determinant `8613 / 1600000000000`, the reciprocal of the radicand in
`limitConstant`. -/
theorem covMatrix_det : covMatrix.det = 8613 / 1600000000000 := by
  sorry

end DoublingAnagram
