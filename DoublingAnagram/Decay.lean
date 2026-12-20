/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoublingAnagram.Chain
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential decay of the transfer chain on the box -/

@[expose] public section

namespace DoublingAnagram

/-- An explicit exponential decay rate of the transfer chain on the box `[-π, π]^9`. -/
noncomputable def decayRate : ℝ := 1 / 1000000

/-- The decay rate is positive. -/
theorem decayRate_pos : 0 < decayRate := by
  unfold decayRate
  norm_num

/-! ### Finite sums and unit phases -/

/-- A sum over `Fin 10` written out term by term. -/
theorem sum_univ_ten {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

/-- A sum over `Fin 9` written out term by term. -/
theorem sum_univ_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

/-- The unit phase `e^{ix}`. -/
noncomputable def phaseOf (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

/-- The real part of a unit phase is a cosine. -/
theorem phaseOf_re (x : ℝ) : (phaseOf x).re = Real.cos x := Complex.exp_ofReal_mul_I_re x

/-- The imaginary part of a unit phase is a sine. -/
theorem phaseOf_im (x : ℝ) : (phaseOf x).im = Real.sin x := Complex.exp_ofReal_mul_I_im x

/-- A unit phase has norm one. -/
theorem norm_phaseOf (x : ℝ) : ‖phaseOf x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

/-- Unit phases multiply by adding their angles. -/
theorem phaseOf_add (x y : ℝ) : phaseOf (x + y) = phaseOf x * phaseOf y := by
  rw [phaseOf, phaseOf, phaseOf, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The squared norm of a complex number in coordinates. -/
theorem sq_norm_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The norm of the averaging factor `1 / 10`. -/
theorem norm_one_div_ten : ‖(1 / 10 : ℂ)‖ = 1 / 10 := by
  rw [norm_div, norm_one, Complex.norm_ofNat]

/-! ### Chords -/

/-- The chord length `|e^{ix} - 1|`. -/
noncomputable def chordOf (x : ℝ) : ℝ := ‖phaseOf x - 1‖

/-- Chord lengths are nonnegative. -/
theorem chordOf_nonneg (x : ℝ) : 0 ≤ chordOf x := norm_nonneg _

/-- The squared chord length is `2 - 2 cos x`. -/
theorem chordOf_sq (x : ℝ) : chordOf x ^ 2 = 2 - 2 * Real.cos x := by
  rw [chordOf, sq_norm_eq, Complex.sub_re, Complex.sub_im, phaseOf_re, phaseOf_im,
    Complex.one_re, Complex.one_im]
  linear_combination Real.sin_sq_add_cos_sq x

/-- Chord lengths are subadditive. -/
theorem chordOf_add_le (x y : ℝ) : chordOf (x + y) ≤ chordOf x + chordOf y := by
  have h : phaseOf (x + y) - 1 = phaseOf x * (phaseOf y - 1) + (phaseOf x - 1) := by
    rw [phaseOf_add]
    ring
  unfold chordOf
  rw [h]
  calc _ ≤ ‖phaseOf x * (phaseOf y - 1)‖ + ‖phaseOf x - 1‖ := norm_add_le _ _
    _ = ‖phaseOf x - 1‖ + ‖phaseOf y - 1‖ := by
      rw [norm_mul, norm_phaseOf, one_mul, add_comm]

/-- Chord lengths are even. -/
theorem chordOf_neg (x : ℝ) : chordOf (-x) = chordOf x := by
  have h : chordOf (-x) ^ 2 = chordOf x ^ 2 := by
    rw [chordOf_sq, chordOf_sq, Real.cos_neg]
  exact (pow_left_inj₀ (chordOf_nonneg _) (chordOf_nonneg _) two_ne_zero).1 h

/-- Chord lengths are subadditive along differences. -/
theorem chordOf_sub_le (x y : ℝ) : chordOf (x - y) ≤ chordOf x + chordOf y := by
  rw [sub_eq_add_neg, ← chordOf_neg y]
  exact chordOf_add_le x (-y)

/-- A chord is unchanged when its argument is replaced by a negated equal argument. -/
theorem chordOf_eq_of_neg {x y : ℝ} (h : x = -y) : chordOf x = chordOf y := by
  rw [h, chordOf_neg]

/-- Jordan's inequality in chord form on `[-π, π]`. -/
theorem four_sq_le_chordOf_sq (x : ℝ) (hx : |x| ≤ Real.pi) :
    4 * x ^ 2 ≤ Real.pi ^ 2 * chordOf x ^ 2 := by
  have hp : 0 < Real.pi ^ 2 := by positivity
  have hp0 : Real.pi ^ 2 ≠ 0 := hp.ne'
  have h := mul_le_mul_of_nonneg_left (Real.cos_le_one_sub_mul_cos_sq hx) hp.le
  have e : Real.pi ^ 2 * (2 / Real.pi ^ 2 * x ^ 2) = 2 * x ^ 2 := by
    field_simp
  rw [chordOf_sq]
  linarith

/-- The crude bound `π² ≤ 10`. -/
theorem pi_sq_le_ten : Real.pi ^ 2 ≤ 10 := by
  have h1 := Real.pi_lt_d2
  have h0 := Real.pi_pos
  nlinarith

/-- A short chord on `[-π, π]` forces a small angle. -/
theorem sq_le_of_chordOf_le (x r : ℝ) (hx : |x| ≤ Real.pi) (h : chordOf x ≤ 8 * r) :
    x ^ 2 ≤ 160 * r ^ 2 := by
  have h1 := four_sq_le_chordOf_sq x hx
  have h2 := mul_le_mul_of_nonneg_right pi_sq_le_ten (sq_nonneg (chordOf x))
  have h0 := chordOf_nonneg x
  have h3 : chordOf x ^ 2 ≤ 64 * r ^ 2 := by nlinarith
  linarith

/-! ### Five unit phases -/

/-- Five unit phases add up to less than `5` by the spread of four of them around the fifth. -/
theorem five_phase (p q1 q2 q3 q4 : ℝ) :
    ‖phaseOf p + phaseOf q1 + phaseOf q2 + phaseOf q3 + phaseOf q4‖ ^ 2 +
      (chordOf (q1 - p) ^ 2 + chordOf (q2 - p) ^ 2 + chordOf (q3 - p) ^ 2 +
        chordOf (q4 - p) ^ 2) ≤ 25 := by
  simp only [chordOf_sq, sq_norm_eq, Complex.add_re, Complex.add_im, phaseOf_re, phaseOf_im,
    Real.cos_sub]
  linarith [Real.sin_sq_add_cos_sq p, Real.sin_sq_add_cos_sq q1, Real.sin_sq_add_cos_sq q2,
    Real.sin_sq_add_cos_sq q3, Real.sin_sq_add_cos_sq q4,
    sq_nonneg (Real.cos q1 - Real.cos q2), sq_nonneg (Real.sin q1 - Real.sin q2),
    sq_nonneg (Real.cos q1 - Real.cos q3), sq_nonneg (Real.sin q1 - Real.sin q3),
    sq_nonneg (Real.cos q1 - Real.cos q4), sq_nonneg (Real.sin q1 - Real.sin q4),
    sq_nonneg (Real.cos q2 - Real.cos q3), sq_nonneg (Real.sin q2 - Real.sin q3),
    sq_nonneg (Real.cos q2 - Real.cos q4), sq_nonneg (Real.sin q2 - Real.sin q4),
    sq_nonneg (Real.cos q3 - Real.cos q4), sq_nonneg (Real.sin q3 - Real.sin q4)]

/-- The five-phase bound with the reference phase written last. -/
theorem five_phase_last (q1 q2 q3 q4 p : ℝ) :
    ‖phaseOf q1 + phaseOf q2 + phaseOf q3 + phaseOf q4 + phaseOf p‖ ^ 2 +
      (chordOf (q1 - p) ^ 2 + chordOf (q2 - p) ^ 2 + chordOf (q3 - p) ^ 2 +
        chordOf (q4 - p) ^ 2) ≤ 25 := by
  have e : phaseOf q1 + phaseOf q2 + phaseOf q3 + phaseOf q4 + phaseOf p =
      phaseOf p + phaseOf q1 + phaseOf q2 + phaseOf q3 + phaseOf q4 := by ring
  rw [e]
  exact five_phase p q1 q2 q3 q4

/-- Four unit phases add up to at most `4` in norm. -/
theorem norm_four_phase_le (a b c d : ℝ) :
    ‖phaseOf a + phaseOf b + phaseOf c + phaseOf d‖ ≤ 4 := by
  have h1 := norm_add_le (phaseOf a + phaseOf b + phaseOf c) (phaseOf d)
  have h2 := norm_add_le (phaseOf a + phaseOf b) (phaseOf c)
  have h3 := norm_add_le (phaseOf a) (phaseOf b)
  simp only [norm_phaseOf] at h1 h2 h3
  linarith

/-! ### The digit angles -/

/-- `theta` is a difference of two coordinates when the step vector is. -/
theorem theta_eq_sub (t : Fin 9 → ℝ) (a : Fin 2) (d : Fin 10) (i j : Fin 9)
    (h : ∀ v, step a d v = (if v = i then 1 else 0) - (if v = j then 1 else 0)) :
    theta t a d = t i - t j := by
  simp only [theta, h, Rat.cast_sub, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero]
  simp [mul_sub, Finset.sum_sub_distrib]

/-- `theta` is one coordinate when the step vector is a unit vector. -/
theorem theta_eq_single (t : Fin 9 → ℝ) (a : Fin 2) (d : Fin 10) (i : Fin 9)
    (h : ∀ v, step a d v = if v = i then 1 else 0) : theta t a d = t i := by
  simp only [theta, h, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero]
  simp

/-- `theta` vanishes when the step vector does. -/
theorem theta_eq_zero (t : Fin 9 → ℝ) (a : Fin 2) (d : Fin 10) (h : ∀ v, step a d v = 0) :
    theta t a d = 0 := by
  simp [theta, h]

/-- The twelve digit angles used in the decay estimate. -/
theorem theta_values (t : Fin 9 → ℝ) :
    theta t 0 0 = 0 ∧ theta t 0 1 = t 2 - t 1 ∧ theta t 0 4 = t 8 - t 4 ∧
      theta t 0 5 = t 0 - t 5 ∧ theta t 0 7 = t 4 - t 7 ∧ theta t 0 8 = t 6 - t 8 ∧
      theta t 0 9 = t 8 ∧ theta t 1 5 = t 1 - t 5 ∧ theta t 1 6 = t 3 - t 6 ∧
      theta t 1 7 = t 5 - t 7 ∧ theta t 1 8 = t 7 - t 8 ∧ theta t 1 9 = 0 :=
  ⟨theta_eq_zero t 0 0 (by decide +kernel), theta_eq_sub t 0 1 2 1 (by decide +kernel),
    theta_eq_sub t 0 4 8 4 (by decide +kernel), theta_eq_sub t 0 5 0 5 (by decide +kernel),
    theta_eq_sub t 0 7 4 7 (by decide +kernel), theta_eq_sub t 0 8 6 8 (by decide +kernel),
    theta_eq_single t 0 9 8 (by decide +kernel), theta_eq_sub t 1 5 1 5 (by decide +kernel),
    theta_eq_sub t 1 6 3 6 (by decide +kernel), theta_eq_sub t 1 7 5 7 (by decide +kernel),
    theta_eq_sub t 1 8 7 8 (by decide +kernel), theta_eq_zero t 1 9 (by decide +kernel)⟩

/-! ### The transfer operator in block form -/

/-- The sum of the phases of the digits that leave carry `0`. -/
noncomputable def phaseLo (t : Fin 9 → ℝ) (a : Fin 2) : ℂ :=
  phaseOf (theta t a 0) + phaseOf (theta t a 1) + phaseOf (theta t a 2) +
    phaseOf (theta t a 3) + phaseOf (theta t a 4)

/-- The sum of the phases of the digits that leave carry `1`. -/
noncomputable def phaseHi (t : Fin 9 → ℝ) (a : Fin 2) : ℂ :=
  phaseOf (theta t a 5) + phaseOf (theta t a 6) + phaseOf (theta t a 7) +
    phaseOf (theta t a 8) + phaseOf (theta t a 9)

/-- The carries of the ten digits. -/
theorem carryOut_values :
    carryOut 0 = 0 ∧ carryOut 1 = 0 ∧ carryOut 2 = 0 ∧ carryOut 3 = 0 ∧ carryOut 4 = 0 ∧
      carryOut 5 = 1 ∧ carryOut 6 = 1 ∧ carryOut 7 = 1 ∧ carryOut 8 = 1 ∧ carryOut 9 = 1 := by
  decide

/-- The transfer operator in block form. -/
theorem transfer_eq (t : Fin 9 → ℝ) (x : Fin 2 → ℂ) (a : Fin 2) :
    transfer t x a = 1 / 10 * (phaseLo t a * x 0 + phaseHi t a * x 1) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := carryOut_values
  simp only [transfer, phaseLo, phaseHi, phaseOf]
  rw [sum_univ_ten]
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]
  ring

/-- The initial vector in block form. -/
theorem initVec_eq (t : Fin 9 → ℝ) (a : Fin 2) :
    initVec t a = 1 / 10 * (phaseOf (theta t a 1) + phaseOf (theta t a 2) +
      phaseOf (theta t a 3) + phaseOf (theta t a 4)) := by
  simp only [initVec, phaseOf]
  rw [sum_univ_ten]
  simp (disch := decide) only [ite_eq_left, ite_eq_right]
  ring

/-- Each entry of the initial vector has norm at most `2 / 5`. -/
theorem norm_initVec_le (t : Fin 9 → ℝ) (a : Fin 2) : ‖initVec t a‖ ≤ 2 / 5 := by
  rw [initVec_eq, norm_mul, norm_one_div_ten]
  have h := norm_four_phase_le (theta t a 1) (theta t a 2) (theta t a 3) (theta t a 4)
  linarith

/-! ### The energy estimate -/

/-- The squared Euclidean norm of a carry vector. -/
noncomputable def chainEnergy (x : Fin 2 → ℂ) : ℝ := ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2

/-- Cauchy–Schwarz for two complex products. -/
theorem sq_norm_mul_add_le (u v y z : ℂ) :
    ‖u * y + v * z‖ ^ 2 ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) * (‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h1 : ‖u * y + v * z‖ ≤ ‖u‖ * ‖y‖ + ‖v‖ * ‖z‖ := by
    calc _ ≤ ‖u * y‖ + ‖v * z‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, norm_mul]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖u‖ * ‖z‖ - ‖v‖ * ‖y‖)]

/-- The energy contraction factor of one transfer step. -/
noncomputable def rate (t : Fin 9 → ℝ) : ℝ :=
  (‖phaseLo t 0‖ ^ 2 + ‖phaseHi t 0‖ ^ 2 + ‖phaseLo t 1‖ ^ 2 + ‖phaseHi t 1‖ ^ 2) / 100

/-- The contraction factor is nonnegative. -/
theorem rate_nonneg (t : Fin 9 → ℝ) : 0 ≤ rate t := by
  unfold rate
  positivity

/-- One entry of a transfer step is controlled by the energy. -/
theorem sq_norm_transfer_le (t : Fin 9 → ℝ) (x : Fin 2 → ℂ) (a : Fin 2) :
    ‖transfer t x a‖ ^ 2 ≤ (‖phaseLo t a‖ ^ 2 + ‖phaseHi t a‖ ^ 2) / 100 * chainEnergy x := by
  rw [transfer_eq, norm_mul, mul_pow, norm_one_div_ten]
  have h := sq_norm_mul_add_le (phaseLo t a) (phaseHi t a) (x 0) (x 1)
  unfold chainEnergy
  linarith

/-- One transfer step multiplies the energy by at most `rate t`. -/
theorem chainEnergy_transfer_le (t : Fin 9 → ℝ) (x : Fin 2 → ℂ) :
    chainEnergy (transfer t x) ≤ rate t * chainEnergy x := by
  have h0 := sq_norm_transfer_le t x 0
  have h1 := sq_norm_transfer_le t x 1
  unfold rate
  unfold chainEnergy at h0 h1 ⊢
  linarith

/-- The initial vector has energy at most `1`. -/
theorem chainEnergy_initVec_le (t : Fin 9 → ℝ) : chainEnergy (initVec t) ≤ 1 := by
  have h0 := norm_initVec_le t 0
  have h1 := norm_initVec_le t 1
  have n0 := norm_nonneg (initVec t 0)
  have n1 := norm_nonneg (initVec t 1)
  unfold chainEnergy
  nlinarith

/-- The energy of the chain decays geometrically with ratio `rate t`. -/
theorem chainEnergy_chain_le (t : Fin 9 → ℝ) (k : ℕ) : chainEnergy (chain t k) ≤ rate t ^ k := by
  induction k with
  | zero =>
    rw [chain_zero, pow_zero]
    exact chainEnergy_initVec_le t
  | succ n ih =>
    rw [chain_succ, pow_succ]
    calc chainEnergy (transfer t (chain t n)) ≤ rate t * chainEnergy (chain t n) :=
          chainEnergy_transfer_le _ _
      _ ≤ rate t * rate t ^ n := mul_le_mul_of_nonneg_left ih (rate_nonneg t)
      _ = rate t ^ n * rate t := mul_comm _ _

/-! ### The spread of the phases -/

/-- The nine squared chords of the phase spread, in angle form. -/
noncomputable def chordSum (t : Fin 9 → ℝ) : ℝ :=
  chordOf (theta t 0 1 - theta t 0 0) ^ 2 + chordOf (theta t 0 4 - theta t 0 0) ^ 2 +
    chordOf (theta t 0 5 - theta t 0 9) ^ 2 + chordOf (theta t 0 7 - theta t 0 9) ^ 2 +
    chordOf (theta t 0 8 - theta t 0 9) ^ 2 + chordOf (theta t 1 5 - theta t 1 9) ^ 2 +
    chordOf (theta t 1 6 - theta t 1 9) ^ 2 + chordOf (theta t 1 7 - theta t 1 9) ^ 2 +
    chordOf (theta t 1 8 - theta t 1 9) ^ 2

/-- The nine squared chords of the phase spread, in coordinate form. -/
noncomputable def chordSumT (t : Fin 9 → ℝ) : ℝ :=
  chordOf (t 2 - t 1) ^ 2 + chordOf (t 8 - t 4) ^ 2 + chordOf (t 0 - t 5 - t 8) ^ 2 +
    chordOf (t 4 - t 7 - t 8) ^ 2 + chordOf (t 6 - t 8 - t 8) ^ 2 + chordOf (t 1 - t 5) ^ 2 +
    chordOf (t 3 - t 6) ^ 2 + chordOf (t 5 - t 7) ^ 2 + chordOf (t 7 - t 8) ^ 2

/-- The two forms of the phase spread agree. -/
theorem chordSum_eq (t : Fin 9 → ℝ) : chordSum t = chordSumT t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := theta_values t
  simp only [chordSum, chordSumT, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, sub_zero]

/-- The low block satisfies the five-phase bound. -/
theorem sq_norm_phaseLo_le (t : Fin 9 → ℝ) (a : Fin 2) :
    ‖phaseLo t a‖ ^ 2 + (chordOf (theta t a 1 - theta t a 0) ^ 2 +
      chordOf (theta t a 2 - theta t a 0) ^ 2 + chordOf (theta t a 3 - theta t a 0) ^ 2 +
      chordOf (theta t a 4 - theta t a 0) ^ 2) ≤ 25 :=
  five_phase (theta t a 0) (theta t a 1) (theta t a 2) (theta t a 3) (theta t a 4)

/-- The high block satisfies the five-phase bound. -/
theorem sq_norm_phaseHi_le (t : Fin 9 → ℝ) (a : Fin 2) :
    ‖phaseHi t a‖ ^ 2 + (chordOf (theta t a 5 - theta t a 9) ^ 2 +
      chordOf (theta t a 6 - theta t a 9) ^ 2 + chordOf (theta t a 7 - theta t a 9) ^ 2 +
      chordOf (theta t a 8 - theta t a 9) ^ 2) ≤ 25 :=
  five_phase_last (theta t a 5) (theta t a 6) (theta t a 7) (theta t a 8) (theta t a 9)

/-- The contraction factor is at most one minus the phase spread. -/
theorem rate_le (t : Fin 9 → ℝ) : rate t ≤ 1 - chordSum t / 100 := by
  have h1 := sq_norm_phaseLo_le t 0
  have h2 := sq_norm_phaseHi_le t 0
  have h3 := sq_norm_phaseLo_le t 1
  have h4 := sq_norm_phaseHi_le t 1
  have n1 := sq_nonneg (chordOf (theta t 0 2 - theta t 0 0))
  have n2 := sq_nonneg (chordOf (theta t 0 3 - theta t 0 0))
  have n3 := sq_nonneg (chordOf (theta t 0 6 - theta t 0 9))
  have n4 := sq_nonneg (chordOf (theta t 1 1 - theta t 1 0))
  have n5 := sq_nonneg (chordOf (theta t 1 2 - theta t 1 0))
  have n6 := sq_nonneg (chordOf (theta t 1 3 - theta t 1 0))
  have n7 := sq_nonneg (chordOf (theta t 1 4 - theta t 1 0))
  unfold rate chordSum
  linarith

/-- Chord bounds on the nine spread angles bound every coordinate. -/
theorem sum_sq_le_of_chords (t : Fin 9 → ℝ) (ht : ∀ i, |t i| ≤ Real.pi) (r : ℝ) (hr : 0 ≤ r)
    (g1 : chordOf (t 2 - t 1) ≤ r) (g4 : chordOf (t 8 - t 4) ≤ r)
    (g5 : chordOf (t 0 - t 5 - t 8) ≤ r) (g7 : chordOf (t 4 - t 7 - t 8) ≤ r)
    (g8 : chordOf (t 6 - t 8 - t 8) ≤ r) (g13 : chordOf (t 1 - t 5) ≤ r)
    (g14 : chordOf (t 3 - t 6) ≤ r) (g15 : chordOf (t 5 - t 7) ≤ r)
    (g16 : chordOf (t 7 - t 8) ≤ r) :
    ∑ i, t i ^ 2 ≤ 1440 * r ^ 2 := by
  have c8 : chordOf (t 8) ≤ 3 * r := by
    have e : chordOf (t 8) = chordOf (t 8 - t 4 + (t 4 - t 7 - t 8) + (t 7 - t 8)) :=
      chordOf_eq_of_neg (by ring)
    linarith [chordOf_add_le (t 8 - t 4 + (t 4 - t 7 - t 8)) (t 7 - t 8),
      chordOf_add_le (t 8 - t 4) (t 4 - t 7 - t 8)]
  have c7 : chordOf (t 7) ≤ 2 * r := by
    have e : chordOf (t 7) = chordOf (t 8 - t 4 + (t 4 - t 7 - t 8)) :=
      chordOf_eq_of_neg (by ring)
    linarith [chordOf_add_le (t 8 - t 4) (t 4 - t 7 - t 8)]
  have c4 : chordOf (t 4) ≤ 4 * r := by
    have e : chordOf (t 4) = chordOf (t 8 - (t 8 - t 4)) := congrArg chordOf (by ring)
    linarith [chordOf_sub_le (t 8) (t 8 - t 4)]
  have c5 : chordOf (t 5) ≤ 3 * r := by
    have e : chordOf (t 5) = chordOf (t 7 + (t 5 - t 7)) := congrArg chordOf (by ring)
    linarith [chordOf_add_le (t 7) (t 5 - t 7)]
  have c1 : chordOf (t 1) ≤ 4 * r := by
    have e : chordOf (t 1) = chordOf (t 5 + (t 1 - t 5)) := congrArg chordOf (by ring)
    linarith [chordOf_add_le (t 5) (t 1 - t 5)]
  have c2 : chordOf (t 2) ≤ 5 * r := by
    have e : chordOf (t 2) = chordOf (t 1 + (t 2 - t 1)) := congrArg chordOf (by ring)
    linarith [chordOf_add_le (t 1) (t 2 - t 1)]
  have c6 : chordOf (t 6) ≤ 7 * r := by
    have e : chordOf (t 6) = chordOf (t 6 - t 8 - t 8 + t 8 + t 8) :=
      congrArg chordOf (by ring)
    linarith [chordOf_add_le (t 6 - t 8 - t 8 + t 8) (t 8),
      chordOf_add_le (t 6 - t 8 - t 8) (t 8)]
  have c3 : chordOf (t 3) ≤ 8 * r := by
    have e : chordOf (t 3) = chordOf (t 6 + (t 3 - t 6)) := congrArg chordOf (by ring)
    linarith [chordOf_add_le (t 6) (t 3 - t 6)]
  have c0 : chordOf (t 0) ≤ 7 * r := by
    have e : chordOf (t 0) = chordOf (t 0 - t 5 - t 8 + t 5 + t 8) :=
      congrArg chordOf (by ring)
    linarith [chordOf_add_le (t 0 - t 5 - t 8 + t 5) (t 8),
      chordOf_add_le (t 0 - t 5 - t 8) (t 5)]
  have b0 := sq_le_of_chordOf_le (t 0) r (ht 0) (by linarith)
  have b1 := sq_le_of_chordOf_le (t 1) r (ht 1) (by linarith)
  have b2 := sq_le_of_chordOf_le (t 2) r (ht 2) (by linarith)
  have b3 := sq_le_of_chordOf_le (t 3) r (ht 3) (by linarith)
  have b4 := sq_le_of_chordOf_le (t 4) r (ht 4) (by linarith)
  have b5 := sq_le_of_chordOf_le (t 5) r (ht 5) (by linarith)
  have b6 := sq_le_of_chordOf_le (t 6) r (ht 6) (by linarith)
  have b7 := sq_le_of_chordOf_le (t 7) r (ht 7) (by linarith)
  have b8 := sq_le_of_chordOf_le (t 8) r (ht 8) (by linarith)
  rw [sum_univ_nine]
  linarith

/-- On the box the squared norm of `t` is controlled by the phase spread. -/
theorem sum_sq_le_chordSumT (t : Fin 9 → ℝ) (ht : ∀ i, |t i| ≤ Real.pi) :
    ∑ i, t i ^ 2 ≤ 1440 * chordSumT t := by
  have hS : 0 ≤ chordSumT t := by
    unfold chordSumT
    positivity
  have key : ∀ x, chordOf x ^ 2 ≤ chordSumT t → chordOf x ≤ Real.sqrt (chordSumT t) :=
    fun x hx => (Real.le_sqrt (chordOf_nonneg x) hS).2 hx
  have n1 := sq_nonneg (chordOf (t 2 - t 1))
  have n2 := sq_nonneg (chordOf (t 8 - t 4))
  have n3 := sq_nonneg (chordOf (t 0 - t 5 - t 8))
  have n4 := sq_nonneg (chordOf (t 4 - t 7 - t 8))
  have n5 := sq_nonneg (chordOf (t 6 - t 8 - t 8))
  have n6 := sq_nonneg (chordOf (t 1 - t 5))
  have n7 := sq_nonneg (chordOf (t 3 - t 6))
  have n8 := sq_nonneg (chordOf (t 5 - t 7))
  have n9 := sq_nonneg (chordOf (t 7 - t 8))
  have h := sum_sq_le_of_chords t ht (Real.sqrt (chordSumT t)) (Real.sqrt_nonneg _)
    (key _ (by unfold chordSumT; linarith)) (key _ (by unfold chordSumT; linarith))
    (key _ (by unfold chordSumT; linarith)) (key _ (by unfold chordSumT; linarith))
    (key _ (by unfold chordSumT; linarith)) (key _ (by unfold chordSumT; linarith))
    (key _ (by unfold chordSumT; linarith)) (key _ (by unfold chordSumT; linarith))
    (key _ (by unfold chordSumT; linarith))
  rwa [Real.sq_sqrt hS] at h

/-- On the box the contraction factor is at most a Gaussian in `t`. -/
theorem rate_le_exp (t : Fin 9 → ℝ) (ht : ∀ i, |t i| ≤ Real.pi) :
    rate t ≤ Real.exp (-(∑ i, t i ^ 2) / 144000) := by
  have h1 := rate_le t
  rw [chordSum_eq] at h1
  have h2 := sum_sq_le_chordSumT t ht
  have h3 := Real.add_one_le_exp (-(∑ i, t i ^ 2) / 144000)
  linarith

/-- On the box the transfer chain decays like a Gaussian in `t`, uniformly in the length. -/
theorem norm_chain_le (t : Fin 9 → ℝ) (ht : ∀ i, |t i| ≤ Real.pi) (k : ℕ) :
    ‖chain t k 0‖ ≤ Real.exp (-(decayRate * k * ∑ i, t i ^ 2)) := by
  have hX : 0 ≤ ∑ i, t i ^ 2 := by positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkX := mul_nonneg hk hX
  have h1 : ‖chain t k 0‖ ^ 2 ≤ chainEnergy (chain t k) := by
    unfold chainEnergy
    linarith [sq_nonneg ‖chain t k 1‖]
  have h2 := chainEnergy_chain_le t k
  have h3 := pow_le_pow_left₀ (rate_nonneg t) (rate_le_exp t ht) k
  rw [← Real.exp_nat_mul] at h3
  have h4 : Real.exp (k * (-(∑ i, t i ^ 2) / 144000)) ≤
      Real.exp (-(decayRate * k * ∑ i, t i ^ 2)) ^ 2 := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    unfold decayRate
    push_cast
    linarith
  have h5 : ‖chain t k 0‖ ^ 2 ≤ Real.exp (-(decayRate * k * ∑ i, t i ^ 2)) ^ 2 := by
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le h5

end DoublingAnagram
