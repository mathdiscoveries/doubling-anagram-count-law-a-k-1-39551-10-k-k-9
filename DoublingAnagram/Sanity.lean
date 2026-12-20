/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Specification Sanity Checks for `DoublingAnagram`

Imports `Challenge` (never `Defs` or `Solution`) and provides standalone affirmative and
negative tests covering every project-local definition in `Challenge.lean`.

The two compared theorems `C0` and `C2` in `comparator.json` are closed propositions with no
hypotheses, so no hypothesis-satisfiability witness applies to them.
-/

@[expose] public section

namespace DoublingAnagram.Sanity

/-! ### `carryOut` and `outDigit` -/

/-- Doubling the digit `7` carries. -/
theorem sanity_carryOut_pos : carryOut 7 = 1 := by decide

/-- Doubling the digit `4` does not carry. -/
theorem sanity_carryOut_neg : carryOut 4 ≠ 1 := by decide

/-- `2 * 7 + 1 = 15`, so the digit written is `5`. -/
theorem sanity_outDigit_pos : outDigit 1 7 = 5 := by decide

/-- `2 * 7 + 0 = 14`, so the digit written is `4`, not `5`. -/
theorem sanity_outDigit_neg : outDigit 0 7 ≠ 5 := by decide

/-! ### `step` -/

/-- With carry `1` the digit `7` produces a `5` and consumes no `5`. -/
theorem sanity_step_pos : step 1 7 5 = 1 := by decide +kernel

/-- With carry `0` the digit `7` consumes a `7` and produces a `4`, so the entry at `7`
is `-1`. -/
theorem sanity_step_pos_consumed : step 0 7 7 = -1 := by decide +kernel

/-- The entry of `step 0 7` at the digit value `7` is not `1`. -/
theorem sanity_step_neg : step 0 7 7 ≠ 1 := by decide +kernel

/-! ### `covMatrix` -/

/-- The `(0, 0)` entry of the long-run covariance matrix is `2 / 25`. -/
theorem sanity_covMatrix_pos : covMatrix 0 0 = 2 / 25 := by decide +kernel

/-- The `(0, 1)` entry is `-1 / 20`. -/
theorem sanity_covMatrix_pos_offdiag : covMatrix 0 1 = -1 / 20 := by decide +kernel

/-- The matrix is not diagonal: the `(0, 1)` entry is nonzero. -/
theorem sanity_covMatrix_neg : covMatrix 0 1 ≠ 0 := by decide +kernel

/-! ### `anagramCount` -/

/-- No one-digit number is a digit rearrangement of its double. -/
theorem sanity_anagramCount_pos : anagramCount 1 = 0 := by decide +kernel

/-- `125874` is counted by `anagramCount 6` (`2 * 125874 = 251748`), so the six-digit count
is positive. -/
theorem sanity_anagramCount_pos_six : 0 < anagramCount 6 := by
  have hd : (Nat.digits 10 (2 * 125874)).Perm (Nat.digits 10 125874) := by decide +kernel
  have hmem : 125874 ∈ (Finset.Ico (10 ^ (6 - 1)) (10 ^ 6)).filter fun n =>
      2 * n < 10 ^ 6 ∧ (Nat.digits 10 (2 * n)).Perm (Nat.digits 10 n) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, hd⟩
  exact Finset.card_pos.mpr ⟨_, hmem⟩

/-- The six-digit count is not zero. -/
theorem sanity_anagramCount_neg : anagramCount 6 ≠ 0 :=
  Nat.pos_iff_ne_zero.mp sanity_anagramCount_pos_six

/-! ### `limitConstant` -/

/-- The limiting constant is positive. -/
theorem sanity_limitConstant_pos : 0 < limitConstant := by
  unfold limitConstant
  positivity

/-- The limiting constant is not zero. -/
theorem sanity_limitConstant_neg : limitConstant ≠ 0 := by
  unfold limitConstant
  positivity

end DoublingAnagram.Sanity
