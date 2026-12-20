/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoublingAnagram.Chain
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! # Pointwise limit of the scaled transfer chain -/

@[expose] public section

namespace DoublingAnagram

open Complex (I)

/-- Summing a function of the outgoing carry over the ten digits. -/
theorem sum_carryOut {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    ∑ d : Fin 10, f (carryOut d) = 5 • f 0 + 5 • f 1 := by
  rw [Finset.sum_comp f carryOut]
  have h : (Finset.univ : Finset (Fin 10)).image carryOut = Finset.univ := by decide
  have h0 : {d ∈ (Finset.univ : Finset (Fin 10)) | carryOut d = 0}.card = 5 := by decide
  have h1 : {d ∈ (Finset.univ : Finset (Fin 10)) | carryOut d = 1}.card = 5 := by decide
  rw [h, Fin.sum_univ_two, h0, h1]

/-- Each digit value is produced as often as it is consumed over the twenty transitions. -/
theorem step_sum (v : Fin 9) : ∑ a : Fin 2, ∑ d : Fin 10, step a d v = 0 := by
  have hZ : ∀ v : Fin 9, ∑ a : Fin 2, ∑ d : Fin 10,
      ((if (outDigit a d).val = v.val then 1 else 0) -
        (if d.val = v.val then 1 else 0) : ℤ) = 0 := by decide
  have h := congrArg (Int.cast : ℤ → ℚ) (hZ v)
  push_cast at h
  exact h

/-- A step is a difference of two indicators. -/
theorem abs_step_le (a : Fin 2) (d : Fin 10) (v : Fin 9) : |(step a d v : ℝ)| ≤ 1 := by
  unfold step
  split_ifs <;> norm_num

/-- The phases of the twenty transitions sum to zero. -/
theorem sum_theta (t : Fin 9 → ℝ) : ∑ a : Fin 2, ∑ d : Fin 10, theta t a d = 0 := by
  unfold theta
  calc ∑ a : Fin 2, ∑ d : Fin 10, ∑ v : Fin 9, t v * (step a d v : ℝ)
      = ∑ a : Fin 2, ∑ v : Fin 9, ∑ d : Fin 10, t v * (step a d v : ℝ) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ v : Fin 9, ∑ a : Fin 2, ∑ d : Fin 10, t v * (step a d v : ℝ) := Finset.sum_comm
    _ = ∑ v : Fin 9, t v * ((∑ a : Fin 2, ∑ d : Fin 10, step a d v : ℚ) : ℝ) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        push_cast
        simp only [Finset.mul_sum]
    _ = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [step_sum v, Rat.cast_zero, mul_zero]

/-- Every phase is bounded by the `ℓ¹` norm of `t`. -/
theorem abs_theta_le (t : Fin 9 → ℝ) (a : Fin 2) (d : Fin 10) :
    |theta t a d| ≤ ∑ v : Fin 9, |t v| := by
  unfold theta
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_step_le a d v)

/-- Mean phase of the block with incoming carry `a`. -/
noncomputable def ell (t : Fin 9 → ℝ) (a : Fin 2) : ℝ := 1 / 10 * ∑ d : Fin 10, theta t a d

/-- Second-order coefficient of the block with incoming carry `a`. -/
noncomputable def sv (t : Fin 9 → ℝ) (a : Fin 2) : ℝ :=
  1 / 10 * ∑ d : Fin 10, (theta t a d ^ 2 / 2 + theta t a d * ell t (carryOut d))

theorem ell_zero_add_ell_one (t : Fin 9 → ℝ) : ell t 0 + ell t 1 = 0 := by
  have h := sum_theta t
  rw [Fin.sum_univ_two] at h
  unfold ell
  linarith

/-- Exchange of a finite index sum with a quadratic form in `t`. -/
theorem bilin_swap {X : Type*} [Fintype X] (p q : X → Fin 9 → ℝ) (t : Fin 9 → ℝ) :
    ∑ i : Fin 9, ∑ j : Fin 9, (∑ x : X, p x i * q x j) * t i * t j =
      ∑ x : X, (∑ i : Fin 9, t i * p x i) * (∑ j : Fin 9, t j * q x j) := by
  calc ∑ i : Fin 9, ∑ j : Fin 9, (∑ x : X, p x i * q x j) * t i * t j
      = ∑ i : Fin 9, ∑ j : Fin 9, ∑ x : X, p x i * q x j * t i * t j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ i : Fin 9, ∑ x : X, ∑ j : Fin 9, p x i * q x j * t i * t j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ x : X, ∑ i : Fin 9, ∑ j : Fin 9, p x i * q x j * t i * t j := Finset.sum_comm
    _ = ∑ x : X, (∑ i : Fin 9, t i * p x i) * (∑ j : Fin 9, t j * q x j) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Splitting a quadratic form whose matrix is a symmetrised sum. -/
theorem quad_split (A B c : Fin 9 → Fin 9 → ℝ)
    (hc : ∀ i j, c i j = 1 / 20 * A i j + 1 / 200 * (B i j + B j i)) (t : Fin 9 → ℝ) :
    ∑ i : Fin 9, ∑ j : Fin 9, c i j * t i * t j =
      1 / 20 * (∑ i : Fin 9, ∑ j : Fin 9, A i j * t i * t j) +
        1 / 100 * ∑ i : Fin 9, ∑ j : Fin 9, B i j * t i * t j := by
  have hsym : ∑ i : Fin 9, ∑ j : Fin 9, B j i * t i * t j =
      ∑ i : Fin 9, ∑ j : Fin 9, B i j * t i * t j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h : ∑ i : Fin 9, ∑ j : Fin 9, c i j * t i * t j =
      1 / 20 * (∑ i : Fin 9, ∑ j : Fin 9, A i j * t i * t j) +
        1 / 200 * (∑ i : Fin 9, ∑ j : Fin 9, B i j * t i * t j) +
        1 / 200 * (∑ i : Fin 9, ∑ j : Fin 9, B j i * t i * t j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hc]; ring
  rw [h, hsym]
  ring

/-- The covariance matrix over the reals, as sums of products of steps. -/
theorem covMatrix_cast (i j : Fin 9) :
    (covMatrix i j : ℝ) =
      1 / 20 * (∑ a : Fin 2, ∑ d : Fin 10, (step a d i : ℝ) * (step a d j : ℝ)) +
        1 / 200 * ((∑ a : Fin 2, ∑ d : Fin 10, ∑ e : Fin 10,
            (step a d i : ℝ) * (step (carryOut d) e j : ℝ)) +
          ∑ a : Fin 2, ∑ d : Fin 10, ∑ e : Fin 10,
            (step a d j : ℝ) * (step (carryOut d) e i : ℝ)) := by
  simp only [covMatrix]
  push_cast
  simp only [Finset.sum_add_distrib]

/-- The two second-order coefficients add up to the quadratic form of the covariance matrix. -/
theorem sv_add_eq (t : Fin 9 → ℝ) :
    sv t 0 + sv t 1 = ∑ i : Fin 9, ∑ j : Fin 9, (covMatrix i j : ℝ) * t i * t j := by
  have hA := bilin_swap (X := Fin 2 × Fin 10) (fun x i => (step x.1 x.2 i : ℝ))
    (fun x j => (step x.1 x.2 j : ℝ)) t
  have hB := bilin_swap (X := Fin 2 × Fin 10 × Fin 10) (fun x i => (step x.1 x.2.1 i : ℝ))
    (fun x j => (step (carryOut x.2.1) x.2.2 j : ℝ)) t
  simp only [Fintype.sum_prod_type] at hA hB
  have hq := quad_split
    (fun i j => ∑ a : Fin 2, ∑ d : Fin 10, (step a d i : ℝ) * (step a d j : ℝ))
    (fun i j => ∑ a : Fin 2, ∑ d : Fin 10, ∑ e : Fin 10,
      (step a d i : ℝ) * (step (carryOut d) e j : ℝ))
    (fun i j => (covMatrix i j : ℝ)) covMatrix_cast t
  beta_reduce at hq
  have h2 : sv t 0 + sv t 1 = ∑ a : Fin 2, sv t a := (Fin.sum_univ_two _).symm
  have hL : ∑ a : Fin 2, sv t a =
      1 / 20 * (∑ a : Fin 2, ∑ d : Fin 10, theta t a d * theta t a d) +
        1 / 100 * ∑ a : Fin 2, ∑ d : Fin 10, ∑ e : Fin 10,
          theta t a d * theta t (carryOut d) e := by
    simp only [sv, ell, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun e _ => by ring
  rw [h2, hL, hq, hA, hB]
  rfl

/-! ## Estimates -/

/-- Averaging bound for a real ten-term sum. -/
theorem abs_avg_le (f : Fin 10 → ℝ) (c : ℝ) (h : ∀ d, |f d| ≤ c) :
    |1 / 10 * ∑ d : Fin 10, f d| ≤ c := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
  have h1 : |∑ d : Fin 10, f d| ≤ ∑ _d : Fin 10, c :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => h d)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1
  linarith

/-- Averaging bound for a complex ten-term sum. -/
theorem norm_avg_le (f : Fin 10 → ℂ) (c : ℝ) (h : ∀ d, ‖f d‖ ≤ c) :
    ‖(1 / 10 : ℂ) * ∑ d : Fin 10, f d‖ ≤ c := by
  have h0 : ‖(1 / 10 : ℂ)‖ = 1 / 10 := by rw [norm_div, norm_one, Complex.norm_ofNat]
  have h1 : ‖∑ d : Fin 10, f d‖ ≤ ∑ _d : Fin 10, c :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => h d)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1
  rw [norm_mul, h0]
  linarith

/-- The norm of a real number seen as a complex number. -/
theorem norm_ofReal_le {x c : ℝ} (h : |x| ≤ c) : ‖(x : ℂ)‖ ≤ c := by
  rwa [Complex.norm_real, Real.norm_eq_abs]

section Bounds

variable {t : Fin 9 → ℝ} {u : ℝ}

theorem abs_ell_le (hu : ∀ a d, |theta t a d| ≤ u) (a : Fin 2) : |ell t a| ≤ u :=
  abs_avg_le _ u fun d => hu a d

theorem abs_sv_le (hu : ∀ a d, |theta t a d| ≤ u) (a : Fin 2) : |sv t a| ≤ 3 / 2 * u ^ 2 := by
  refine abs_avg_le _ _ fun d => ?_
  have h1 := hu a d
  have h2 := abs_ell_le hu (carryOut d)
  have hu0 : 0 ≤ u := (abs_nonneg _).trans h1
  have h3 : |theta t a d ^ 2 / 2| ≤ u ^ 2 / 2 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  have h4 : |theta t a d * ell t (carryOut d)| ≤ u ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul h1 h2 (abs_nonneg _) hu0
  calc |theta t a d ^ 2 / 2 + theta t a d * ell t (carryOut d)|
      ≤ |theta t a d ^ 2 / 2| + |theta t a d * ell t (carryOut d)| := abs_add_le _ _
    _ ≤ 3 / 2 * u ^ 2 := by linarith

end Bounds

/-- Second-order correction of the approximate eigenvector. -/
noncomputable def corr (t : Fin 9 → ℝ) (a : Fin 2) : ℝ := (sv t 0 + sv t 1) / 2 - sv t a

/-- Approximate leading eigenvalue of the transfer operator. -/
noncomputable def lam (t : Fin 9 → ℝ) : ℝ := 1 - (sv t 0 + sv t 1) / 2

/-- Approximate leading eigenvector of the transfer operator. -/
noncomputable def vec (t : Fin 9 → ℝ) : Fin 2 → ℂ := fun a =>
  1 + (ell t a : ℂ) * I + (corr t a : ℂ)

theorem corr_zero_add_corr_one (t : Fin 9 → ℝ) : corr t 0 + corr t 1 = 0 := by
  unfold corr
  ring

section Bounds

variable {t : Fin 9 → ℝ} {u : ℝ}

theorem abs_corr_le (hu : ∀ a d, |theta t a d| ≤ u) : ∀ a : Fin 2, |corr t a| ≤ 3 / 2 * u ^ 2 := by
  have h0 := abs_le.mp (abs_sv_le hu 0)
  have h1 := abs_le.mp (abs_sv_le hu 1)
  rw [Fin.forall_fin_two]
  constructor <;> rw [abs_le] <;> unfold corr <;> constructor <;> linarith

theorem abs_lam_le (hu : ∀ a d, |theta t a d| ≤ u) (hu1 : u ≤ 1)
    (hQ : 0 ≤ sv t 0 + sv t 1) : |lam t| ≤ 1 := by
  have h0 := abs_le.mp (abs_sv_le hu 0)
  have h1 := abs_le.mp (abs_sv_le hu 1)
  have hu0 : 0 ≤ u := (abs_nonneg _).trans (hu 0 0)
  have h2 : u ^ 2 ≤ 1 := by nlinarith
  rw [abs_le]
  unfold lam
  constructor <;> linarith

end Bounds

/-- Second-order Taylor bound for a unit phase. -/
theorem norm_exp_mul_I_sub_le (x : ℝ) (hx : |x| ≤ 1) :
    ‖Complex.exp ((x : ℂ) * I) - (1 + (x : ℂ) * I - (x : ℂ) ^ 2 / 2)‖ ≤ |x| ^ 3 := by
  have hn : ‖(x : ℂ) * I‖ = |x| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h := Complex.exp_bound (x := (x : ℂ) * I) (by rw [hn]; exact hx) (n := 3) (by norm_num)
  rw [hn] at h
  have hs : ∑ m ∈ Finset.range 3, ((x : ℂ) * I) ^ m / (m.factorial : ℂ) =
      1 + (x : ℂ) * I - (x : ℂ) ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]
    linear_combination ((x : ℂ) ^ 2 / 2) * Complex.I_mul_I
  rw [hs] at h
  refine h.trans (mul_le_of_le_one_right (by positivity) ?_)
  norm_num

/-- One digit of the transfer operator applied to the approximate eigenvector. -/
theorem digit_residual (θ ℓ c u : ℝ) (hu1 : u ≤ 1) (hθ : |θ| ≤ u) (hℓ : |ℓ| ≤ u)
    (hc : |c| ≤ 3 / 2 * u ^ 2) :
    ‖Complex.exp ((θ : ℂ) * I) * (1 + (ℓ : ℂ) * I + (c : ℂ)) -
        ((1 - ((θ : ℂ) ^ 2 / 2 + (θ : ℂ) * (ℓ : ℂ)) + (c : ℂ)) + ((θ : ℂ) + (ℓ : ℂ)) * I)‖ ≤
      25 / 4 * u ^ 3 := by
  have hu0 : 0 ≤ u := (abs_nonneg θ).trans hθ
  have nθ : ‖(θ : ℂ)‖ ≤ u := norm_ofReal_le hθ
  have nℓ : ‖(ℓ : ℂ)‖ ≤ u := norm_ofReal_le hℓ
  have nc : ‖(c : ℂ)‖ ≤ 3 / 2 * u ^ 2 := norm_ofReal_le hc
  have hA : ‖Complex.exp ((θ : ℂ) * I) - (1 + (θ : ℂ) * I - (θ : ℂ) ^ 2 / 2)‖ ≤ u ^ 3 :=
    (norm_exp_mul_I_sub_le θ (hθ.trans hu1)).trans (pow_le_pow_left₀ (abs_nonneg θ) hθ 3)
  have hV : ‖1 + (ℓ : ℂ) * I + (c : ℂ)‖ ≤ 1 + u + 3 / 2 * u ^ 2 := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) nc)
    · exact norm_one.le
    · rw [norm_mul, Complex.norm_I, mul_one]
      exact nℓ
  have t1 : ‖(Complex.exp ((θ : ℂ) * I) - (1 + (θ : ℂ) * I - (θ : ℂ) ^ 2 / 2)) *
      (1 + (ℓ : ℂ) * I + (c : ℂ))‖ ≤ u ^ 3 * (1 + u + 3 / 2 * u ^ 2) := by
    rw [norm_mul]
    exact mul_le_mul hA hV (norm_nonneg _) (by positivity)
  have t2 : ‖(θ : ℂ) * (c : ℂ) * I‖ ≤ u * (3 / 2 * u ^ 2) := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
    exact mul_le_mul nθ nc (norm_nonneg _) hu0
  have hθ2 : ‖(θ : ℂ) ^ 2 / 2‖ ≤ u ^ 2 / 2 := by
    rw [norm_div, norm_pow, Complex.norm_ofNat]
    have := pow_le_pow_left₀ (norm_nonneg (θ : ℂ)) nθ 2
    linarith
  have t3 : ‖(θ : ℂ) ^ 2 / 2 * (ℓ : ℂ) * I‖ ≤ u ^ 2 / 2 * u := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
    exact mul_le_mul hθ2 nℓ (norm_nonneg _) (by positivity)
  have t4 : ‖(θ : ℂ) ^ 2 / 2 * (c : ℂ)‖ ≤ u ^ 2 / 2 * (3 / 2 * u ^ 2) := by
    rw [norm_mul]
    exact mul_le_mul hθ2 nc (norm_nonneg _) (by positivity)
  have e : Complex.exp ((θ : ℂ) * I) * (1 + (ℓ : ℂ) * I + (c : ℂ)) -
        ((1 - ((θ : ℂ) ^ 2 / 2 + (θ : ℂ) * (ℓ : ℂ)) + (c : ℂ)) + ((θ : ℂ) + (ℓ : ℂ)) * I) =
      (Complex.exp ((θ : ℂ) * I) - (1 + (θ : ℂ) * I - (θ : ℂ) ^ 2 / 2)) *
          (1 + (ℓ : ℂ) * I + (c : ℂ)) + (θ : ℂ) * (c : ℂ) * I -
        (θ : ℂ) ^ 2 / 2 * (ℓ : ℂ) * I - (θ : ℂ) ^ 2 / 2 * (c : ℂ) := by
    linear_combination ((θ : ℂ) * (ℓ : ℂ)) * Complex.I_mul_I
  rw [e]
  have h4 : u ^ 4 ≤ u ^ 3 := by nlinarith [mul_nonneg (pow_nonneg hu0 3) (sub_nonneg.2 hu1)]
  have h5 : u ^ 5 ≤ u ^ 3 := by
    nlinarith [mul_nonneg (pow_nonneg hu0 3) (sub_nonneg.2 hu1),
      mul_nonneg (pow_nonneg hu0 4) (sub_nonneg.2 hu1)]
  have h6 := (norm_sub_le
    ((Complex.exp ((θ : ℂ) * I) - (1 + (θ : ℂ) * I - (θ : ℂ) ^ 2 / 2)) *
      (1 + (ℓ : ℂ) * I + (c : ℂ)) + (θ : ℂ) * (c : ℂ) * I - (θ : ℂ) ^ 2 / 2 * (ℓ : ℂ) * I)
    ((θ : ℂ) ^ 2 / 2 * (c : ℂ)))
  have h7 := (norm_sub_le
    ((Complex.exp ((θ : ℂ) * I) - (1 + (θ : ℂ) * I - (θ : ℂ) ^ 2 / 2)) *
      (1 + (ℓ : ℂ) * I + (c : ℂ)) + (θ : ℂ) * (c : ℂ) * I)
    ((θ : ℂ) ^ 2 / 2 * (ℓ : ℂ) * I))
  have h8 := (norm_add_le
    ((Complex.exp ((θ : ℂ) * I) - (1 + (θ : ℂ) * I - (θ : ℂ) ^ 2 / 2)) *
      (1 + (ℓ : ℂ) * I + (c : ℂ)))
    ((θ : ℂ) * (c : ℂ) * I))
  linarith

/-- A sum of ten terms of the second-order shape, split into its five pieces. -/
theorem sum_form {ι : Type*} (s : Finset ι) (X C Θ Λ : ι → ℂ) (z : ℂ) :
    ∑ i ∈ s, ((1 - X i + C i) + (Θ i + Λ i) * z) =
      (s.card : ℂ) - ∑ i ∈ s, X i + ∑ i ∈ s, C i + (∑ i ∈ s, Θ i + ∑ i ∈ s, Λ i) * z := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, add_mul,
    Finset.sum_mul, nsmul_eq_mul, mul_one]

section Bounds

variable {t : Fin 9 → ℝ} {u : ℝ}

/-- The approximate eigenvector is an eigenvector up to third order. -/
theorem norm_transfer_vec_sub_le (hu : ∀ a d, |theta t a d| ≤ u) (hu1 : u ≤ 1) (a : Fin 2) :
    ‖transfer t (vec t) a - (lam t : ℂ) * vec t a‖ ≤ 10 * u ^ 3 := by
  have hu0 : 0 ≤ u := (abs_nonneg _).trans (hu 0 0)
  have r1 : ∑ d : Fin 10, (theta t a d ^ 2 / 2 + theta t a d * ell t (carryOut d)) =
      10 * sv t a := by
    unfold sv
    ring
  have r2 : ∑ d : Fin 10, theta t a d = 10 * ell t a := by
    unfold ell
    ring
  have r3 : ∑ d : Fin 10, corr t (carryOut d) = 0 := by
    rw [sum_carryOut (fun b => corr t b)]
    have := corr_zero_add_corr_one t
    simp only [nsmul_eq_mul]
    push_cast
    linarith
  have r4 : ∑ d : Fin 10, ell t (carryOut d) = 0 := by
    rw [sum_carryOut (fun b => ell t b)]
    have := ell_zero_add_ell_one t
    simp only [nsmul_eq_mul]
    push_cast
    linarith
  have c1 : ∑ d : Fin 10, ((theta t a d : ℂ) ^ 2 / 2 +
      (theta t a d : ℂ) * (ell t (carryOut d) : ℂ)) = 10 * (sv t a : ℂ) := by
    exact_mod_cast r1
  have c2 : ∑ d : Fin 10, (theta t a d : ℂ) = 10 * (ell t a : ℂ) := by
    exact_mod_cast r2
  have c3 : ∑ d : Fin 10, (corr t (carryOut d) : ℂ) = 0 := by
    exact_mod_cast r3
  have c4 : ∑ d : Fin 10, (ell t (carryOut d) : ℂ) = 0 := by
    exact_mod_cast r4
  have hS : (1 / 10 : ℂ) * ∑ d : Fin 10,
      ((1 - ((theta t a d : ℂ) ^ 2 / 2 + (theta t a d : ℂ) * (ell t (carryOut d) : ℂ)) +
        (corr t (carryOut d) : ℂ)) +
        ((theta t a d : ℂ) + (ell t (carryOut d) : ℂ)) * I) =
      (1 - (sv t a : ℂ)) + (ell t a : ℂ) * I := by
    rw [sum_form, c1, c2, c3, c4]
    simp only [Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  have key : transfer t (vec t) a - (lam t : ℂ) * vec t a =
      1 / 10 * ∑ d : Fin 10, (Complex.exp ((theta t a d : ℂ) * I) * vec t (carryOut d) -
        ((1 - ((theta t a d : ℂ) ^ 2 / 2 + (theta t a d : ℂ) * (ell t (carryOut d) : ℂ)) +
          (corr t (carryOut d) : ℂ)) +
          ((theta t a d : ℂ) + (ell t (carryOut d) : ℂ)) * I)) +
        ((sv t 0 + sv t 1 : ℝ) : ℂ) / 2 * ((ell t a : ℂ) * I + (corr t a : ℂ)) := by
    rw [Finset.sum_sub_distrib, mul_sub, hS]
    simp only [transfer, vec, lam, corr]
    push_cast
    ring
  rw [key]
  have b1 := norm_avg_le
    (fun d : Fin 10 => Complex.exp ((theta t a d : ℂ) * I) * vec t (carryOut d) -
      ((1 - ((theta t a d : ℂ) ^ 2 / 2 + (theta t a d : ℂ) * (ell t (carryOut d) : ℂ)) +
        (corr t (carryOut d) : ℂ)) +
        ((theta t a d : ℂ) + (ell t (carryOut d) : ℂ)) * I)) (25 / 4 * u ^ 3)
    (fun d => digit_residual _ _ _ u hu1 (hu a d) (abs_ell_le hu _) (abs_corr_le hu _))
  have hq0 := abs_le.mp (abs_sv_le hu 0)
  have hq1 := abs_le.mp (abs_sv_le hu 1)
  have nq : ‖((sv t 0 + sv t 1 : ℝ) : ℂ) / 2‖ ≤ 3 / 2 * u ^ 2 := by
    rw [norm_div, Complex.norm_ofNat]
    have : ‖((sv t 0 + sv t 1 : ℝ) : ℂ)‖ ≤ 3 * u ^ 2 :=
      norm_ofReal_le (abs_le.mpr ⟨by linarith, by linarith⟩)
    linarith
  have nv : ‖(ell t a : ℂ) * I + (corr t a : ℂ)‖ ≤ u + 3 / 2 * u ^ 2 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_ofReal_le (abs_corr_le hu a)))
    rw [norm_mul, Complex.norm_I, mul_one]
    exact norm_ofReal_le (abs_ell_le hu a)
  have b2 : ‖((sv t 0 + sv t 1 : ℝ) : ℂ) / 2 * ((ell t a : ℂ) * I + (corr t a : ℂ))‖ ≤
      3 / 2 * u ^ 2 * (u + 3 / 2 * u ^ 2) := by
    rw [norm_mul]
    exact mul_le_mul nq nv (norm_nonneg _) (by positivity)
  have h4 : u ^ 4 ≤ u ^ 3 := by nlinarith [mul_nonneg (pow_nonneg hu0 3) (sub_nonneg.2 hu1)]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- The initial vector is `2/5` times the approximate eigenvector up to first order. -/
theorem norm_initVec_sub_le (hu : ∀ a d, |theta t a d| ≤ u) (hu1 : u ≤ 1) (a : Fin 2) :
    ‖initVec t a - (2 / 5 : ℂ) * vec t a‖ ≤ 2 * u := by
  have hu0 : 0 ≤ u := (abs_nonneg _).trans (hu 0 0)
  have h1 : ∑ d : Fin 10, (if 1 ≤ d.val ∧ d.val ≤ 4 then (1 : ℂ) else 0) = 4 := by
    rw [Finset.sum_boole]
    have : (Finset.univ.filter fun d : Fin 10 => 1 ≤ d.val ∧ d.val ≤ 4).card = 4 := by decide
    rw [this]
    norm_num
  have h2 : ∀ d : Fin 10,
      (if 1 ≤ d.val ∧ d.val ≤ 4 then Complex.exp ((theta t a d : ℂ) * I) - 1 else 0) =
        (if 1 ≤ d.val ∧ d.val ≤ 4 then Complex.exp ((theta t a d : ℂ) * I) else 0) -
          (if 1 ≤ d.val ∧ d.val ≤ 4 then (1 : ℂ) else 0) := fun d => by
    split_ifs <;> simp
  have key : initVec t a - (2 / 5 : ℂ) * vec t a =
      1 / 10 * ∑ d : Fin 10, (if 1 ≤ d.val ∧ d.val ≤ 4 then
        Complex.exp ((theta t a d : ℂ) * I) - 1 else 0) -
      2 / 5 * ((ell t a : ℂ) * I + (corr t a : ℂ)) := by
    simp only [h2, Finset.sum_sub_distrib, h1, initVec, vec]
    ring
  rw [key]
  have b1 := norm_avg_le (fun d : Fin 10 => if 1 ≤ d.val ∧ d.val ≤ 4 then
      Complex.exp ((theta t a d : ℂ) * I) - 1 else 0) u (fun d => by
    split_ifs
    · have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := theta t a d)
      rw [mul_comm, Real.norm_eq_abs] at h
      exact h.trans (hu a d)
    · rw [norm_zero]
      exact hu0)
  have nv : ‖(ell t a : ℂ) * I + (corr t a : ℂ)‖ ≤ u + 3 / 2 * u ^ 2 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_ofReal_le (abs_corr_le hu a)))
    rw [norm_mul, Complex.norm_I, mul_one]
    exact norm_ofReal_le (abs_ell_le hu a)
  have b2 : ‖(2 / 5 : ℂ) * ((ell t a : ℂ) * I + (corr t a : ℂ))‖ ≤
      2 / 5 * (u + 3 / 2 * u ^ 2) := by
    rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left nv (by norm_num)
  have h3 : u ^ 2 ≤ u := by nlinarith
  refine (norm_sub_le _ _).trans ?_
  linarith

end Bounds

/-- Iterates of the transfer operator respect subtraction. -/
theorem iterate_transfer_sub (t : Fin 9 → ℝ) (k : ℕ) (x y : Fin 2 → ℂ) :
    (transfer t)^[k] (x - y) = (transfer t)^[k] x - (transfer t)^[k] y := by
  induction k with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, transfer_sub]

/-- Iterates of the transfer operator respect scalar multiplication. -/
theorem iterate_transfer_smul (t : Fin 9 → ℝ) (k : ℕ) (c : ℂ) (x : Fin 2 → ℂ) :
    (transfer t)^[k] (c • x) = c • (transfer t)^[k] x := by
  induction k with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, transfer_smul]

/-- Telescoping: an approximate eigenvector stays one under iteration. -/
theorem norm_iterate_sub_le (t : Fin 9 → ℝ) (c : ℂ) (hc : ‖c‖ ≤ 1) (v : Fin 2 → ℂ) (k : ℕ) :
    ‖(transfer t)^[k] v - c ^ k • v‖ ≤ k * ‖transfer t v - c • v‖ := by
  induction k with
  | zero => simp
  | succ n ih =>
    have e : (transfer t)^[n + 1] v - c ^ (n + 1) • v =
        transfer t ((transfer t)^[n] v - c ^ n • v) + c ^ n • (transfer t v - c • v) := by
      rw [Function.iterate_succ_apply', transfer_sub, transfer_smul, smul_sub, smul_smul,
        pow_succ]
      abel
    rw [e]
    have h1 : ‖transfer t ((transfer t)^[n] v - c ^ n • v)‖ ≤ n * ‖transfer t v - c • v‖ :=
      (norm_transfer_le _ _).trans ih
    have h2 : ‖c ^ n • (transfer t v - c • v)‖ ≤ 1 * ‖transfer t v - c • v‖ := by
      rw [norm_smul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hc) (norm_nonneg _)
    have h3 := norm_add_le (transfer t ((transfer t)^[n] v - c ^ n • v))
      (c ^ n • (transfer t v - c • v))
    push_cast
    linarith

/-- The chain is `2/5` times a power of the approximate eigenvalue, up to an explicit error. -/
theorem norm_chain_sub_le {t : Fin 9 → ℝ} {u : ℝ} (hu : ∀ a d, |theta t a d| ≤ u)
    (hu1 : u ≤ 1) (hQ : 0 ≤ sv t 0 + sv t 1) (k : ℕ) :
    ‖chain t k 0 - (2 / 5 : ℂ) * (lam t : ℂ) ^ k‖ ≤ 3 * u + 4 * k * u ^ 3 := by
  have hu0 : 0 ≤ u := (abs_nonneg _).trans (hu 0 0)
  have hlam : ‖(lam t : ℂ)‖ ≤ 1 := norm_ofReal_le (abs_lam_le hu hu1 hQ)
  have hr : ‖transfer t (vec t) - (lam t : ℂ) • vec t‖ ≤ 10 * u ^ 3 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    exact norm_transfer_vec_sub_le hu hu1 a
  have hi : ‖initVec t - (2 / 5 : ℂ) • vec t‖ ≤ 2 * u := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    exact norm_initVec_sub_le hu hu1 a
  have h1 := (norm_iterate_sub_le t (lam t : ℂ) hlam (vec t) k).trans
    (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg k))
  have e : chain t k - ((2 / 5 : ℂ) * (lam t : ℂ) ^ k) • vec t =
      (transfer t)^[k] (initVec t - (2 / 5 : ℂ) • vec t) +
        (2 / 5 : ℂ) • ((transfer t)^[k] (vec t) - (lam t : ℂ) ^ k • vec t) := by
    rw [iterate_transfer_sub, iterate_transfer_smul, smul_sub, smul_smul]
    unfold chain
    abel
  have n25 : ‖(2 / 5 : ℂ)‖ = 2 / 5 := by
    rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
  have h2 : ‖chain t k - ((2 / 5 : ℂ) * (lam t : ℂ) ^ k) • vec t‖ ≤
      2 * u + 2 / 5 * (k * (10 * u ^ 3)) := by
    rw [e]
    refine (norm_add_le _ _).trans
      (add_le_add ((norm_iterate_transfer_le t k _).trans hi) ?_)
    rw [norm_smul, n25]
    linarith
  have h3 : ‖chain t k 0 - ((2 / 5 : ℂ) * (lam t : ℂ) ^ k) * vec t 0‖ ≤
      2 * u + 2 / 5 * (k * (10 * u ^ 3)) :=
    (norm_le_pi_norm (chain t k - ((2 / 5 : ℂ) * (lam t : ℂ) ^ k) • vec t) 0).trans h2
  have e2 : chain t k 0 - (2 / 5 : ℂ) * (lam t : ℂ) ^ k =
      (chain t k 0 - ((2 / 5 : ℂ) * (lam t : ℂ) ^ k) * vec t 0) +
        (2 / 5 : ℂ) * (lam t : ℂ) ^ k * ((ell t 0 : ℂ) * I + (corr t 0 : ℂ)) := by
    simp only [vec]
    ring
  have nv : ‖(ell t 0 : ℂ) * I + (corr t 0 : ℂ)‖ ≤ u + 3 / 2 * u ^ 2 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_ofReal_le (abs_corr_le hu 0)))
    rw [norm_mul, Complex.norm_I, mul_one]
    exact norm_ofReal_le (abs_ell_le hu 0)
  have h4 : ‖(2 / 5 : ℂ) * (lam t : ℂ) ^ k * ((ell t 0 : ℂ) * I + (corr t 0 : ℂ))‖ ≤
      2 / 5 * (u + 3 / 2 * u ^ 2) := by
    rw [norm_mul, norm_mul, n25, norm_pow]
    have hp : ‖(lam t : ℂ)‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hlam
    have hp0 : 0 ≤ ‖(lam t : ℂ)‖ ^ k := by positivity
    calc 2 / 5 * ‖(lam t : ℂ)‖ ^ k * ‖(ell t 0 : ℂ) * I + (corr t 0 : ℂ)‖
        ≤ 2 / 5 * 1 * (u + 3 / 2 * u ^ 2) := by gcongr
      _ = 2 / 5 * (u + 3 / 2 * u ^ 2) := by ring
  have h5 : u ^ 2 ≤ u := by nlinarith
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  linarith

/-! ## The limit along `t = s / √k` -/

theorem ell_div (s : Fin 9 → ℝ) (r : ℝ) (a : Fin 2) :
    ell (fun i => s i / r) a = ell s a / r := by
  simp only [ell, theta_div]
  rw [← Finset.sum_div]
  ring

theorem sv_div (s : Fin 9 → ℝ) (r : ℝ) (a : Fin 2) :
    sv (fun i => s i / r) a = sv s a / r ^ 2 := by
  simp only [sv, theta_div, ell_div]
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

theorem lam_div_sqrt (s : Fin 9 → ℝ) (k : ℕ) :
    lam (fun i => s i / Real.sqrt k) = 1 + -(sv s 0 + sv s 1) / 2 / k := by
  simp only [lam, sv_div, Real.sq_sqrt (Nat.cast_nonneg k)]
  ring

/-- Collecting the error terms at scale `1 / r`. -/
theorem error_scale (r U : ℝ) (hr : 0 < r) :
    3 * (U / r) + 4 * r ^ 2 * (U / r) ^ 3 = (3 * U + 4 * U ^ 3) / r := by
  have h : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  simp only [div_eq_mul_inv]
  linear_combination (4 * U ^ 3 * r⁻¹ * (r * r⁻¹ + 1)) * h

/-- Pointwise limit of the transfer chain at the central-limit scale, given that the
second-order form is nonnegative. -/
theorem tendsto_chain_scaled (s : Fin 9 → ℝ) (hQ : ∀ t : Fin 9 → ℝ, 0 ≤ sv t 0 + sv t 1) :
    Filter.Tendsto (fun k : ℕ => chain (fun i => s i / Real.sqrt k) k 0) Filter.atTop
      (nhds ((2 / 5 : ℂ) * (Real.exp (-(sv s 0 + sv s 1) / 2) : ℝ))) := by
  have hsq : Filter.Tendsto (fun k : ℕ => Real.sqrt k) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hE : Filter.Tendsto
      (fun k : ℕ => (3 * (∑ v : Fin 9, |s v|) + 4 * (∑ v : Fin 9, |s v|) ^ 3) / Real.sqrt k)
      Filter.atTop (nhds 0) := Filter.Tendsto.div_atTop tendsto_const_nhds hsq
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      ‖chain (fun i => s i / Real.sqrt k) k 0 -
        (2 / 5 : ℂ) * ((1 + -(sv s 0 + sv s 1) / 2 / k : ℝ) : ℂ) ^ k‖ ≤
      (3 * (∑ v : Fin 9, |s v|) + 4 * (∑ v : Fin 9, |s v|) ^ 3) / Real.sqrt k := by
    filter_upwards [hsq.eventually_ge_atTop (max (∑ v : Fin 9, |s v|) 1)] with k hk
    have hrU : (∑ v : Fin 9, |s v|) ≤ Real.sqrt k := le_trans (le_max_left _ _) hk
    have hr0 : 0 < Real.sqrt k := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hk)
    have hu : ∀ a d, |theta (fun i => s i / Real.sqrt k) a d| ≤
        (∑ v : Fin 9, |s v|) / Real.sqrt k := by
      intro a d
      rw [theta_div, abs_div, abs_of_pos hr0]
      exact div_le_div_of_nonneg_right (abs_theta_le s a d) hr0.le
    have hu1 : (∑ v : Fin 9, |s v|) / Real.sqrt k ≤ 1 := by
      rw [div_le_one hr0]
      exact hrU
    have h := norm_chain_sub_le hu hu1 (hQ _) k
    rw [lam_div_sqrt] at h
    have hk2 : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    calc _ ≤ 3 * ((∑ v : Fin 9, |s v|) / Real.sqrt k) +
          4 * (k : ℝ) * ((∑ v : Fin 9, |s v|) / Real.sqrt k) ^ 3 := h
      _ = 3 * ((∑ v : Fin 9, |s v|) / Real.sqrt k) +
          4 * Real.sqrt k ^ 2 * ((∑ v : Fin 9, |s v|) / Real.sqrt k) ^ 3 := by rw [hk2]
      _ = _ := error_scale _ _ hr0
  have hP : Filter.Tendsto
      (fun k : ℕ => (2 / 5 : ℂ) * ((1 + -(sv s 0 + sv s 1) / 2 / k : ℝ) : ℂ) ^ k)
      Filter.atTop (nhds ((2 / 5 : ℂ) * (Real.exp (-(sv s 0 + sv s 1) / 2) : ℝ))) := by
    have h0 := ((Complex.continuous_ofReal.tendsto _).comp
      (Real.tendsto_one_add_div_pow_exp (-(sv s 0 + sv s 1) / 2))).const_mul (2 / 5 : ℂ)
    refine h0.congr fun k => ?_
    simp only [Function.comp_apply, Complex.ofReal_pow]
  have hD := (squeeze_zero_norm' hev hE).add hP
  simp only [sub_add_cancel, zero_add] at hD
  exact hD

end DoublingAnagram
