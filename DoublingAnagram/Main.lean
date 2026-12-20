/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoublingAnagram.Gauss
public import DoublingAnagram.Fourier
public import DoublingAnagram.Decay
public import DoublingAnagram.Local
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The asymptotic count of doubling anagrams

The Fourier identity writes the count as an integral of the transfer chain over the box
`[-π, π]⁹`.  Substituting `t = s / √k` and applying dominated convergence (Gaussian decay on
the box, pointwise Gaussian limit) gives the limit constant.
-/

@[expose] public section

namespace DoublingAnagram

open Filter

/-- The chain integrand after the substitution `t = s / √k`, cut off outside the box. -/
noncomputable def scaled (k : ℕ) (s : Fin 9 → ℝ) : ℂ :=
  box.indicator (fun t => chain t k 0) ((Real.sqrt k)⁻¹ • s)

theorem measurableSet_box : MeasurableSet box := by
  rw [box]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem sv_add_eq_quadForm (t : Fin 9 → ℝ) : sv t 0 + sv t 1 = quadForm t := by
  rw [sv_add_eq, quadForm]

theorem rpow_nine_half (x : ℝ) (hx : 0 ≤ x) : x ^ ((9 : ℝ) / 2) = Real.sqrt x ^ 9 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  norm_num

/-- The substitution `t = s / √k` in the box integral. -/
theorem integral_scaled (k : ℕ) :
    ∫ s : Fin 9 → ℝ, scaled k s = (Real.sqrt k ^ 9 : ℝ) • ∫ t in box, chain t k 0 := by
  have h := MeasureTheory.Measure.integral_comp_smul (μ := MeasureTheory.volume)
    (box.indicator fun t : Fin 9 → ℝ => chain t k 0) (Real.sqrt k)⁻¹
  rw [MeasureTheory.integral_indicator measurableSet_box, Module.finrank_fin_fun, inv_pow,
    inv_inv, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 9)] at h
  exact h

/-- For a fixed `s`, the scaled point eventually lies in the box. -/
theorem eventually_mem_box (s : Fin 9 → ℝ) :
    ∀ᶠ k : ℕ in atTop, (Real.sqrt k)⁻¹ • s ∈ box := by
  have hT : Tendsto (fun k : ℕ => Real.sqrt k) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hT.eventually_ge_atTop ((∑ i, |s i|) / Real.pi + 1)] with k hk
  have hM : 0 ≤ ∑ i, |s i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hdiv : 0 ≤ (∑ i, |s i|) / Real.pi := div_nonneg hM Real.pi_pos.le
  have hpos : 0 < Real.sqrt k := by linarith
  have hle : (∑ i, |s i|) ≤ Real.pi * Real.sqrt k :=
    (div_le_iff₀' Real.pi_pos).mp (by linarith)
  rw [box, Set.mem_univ_pi]
  intro i
  have hi : |s i| ≤ ∑ j, |s j| :=
    Finset.single_le_sum (f := fun j => |s j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have habs : |(Real.sqrt k)⁻¹ * s i| ≤ Real.pi := by
    rw [abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos, mul_comm]
    exact hi.trans hle
  rw [Pi.smul_apply, smul_eq_mul]
  exact abs_le.mp habs

/-- Pointwise limit of the scaled integrand. -/
theorem tendsto_scaled (s : Fin 9 → ℝ) :
    Tendsto (fun k : ℕ => scaled k s) atTop
      (nhds ((2 / 5 : ℂ) * (Real.exp (-(quadForm s) / 2) : ℝ))) := by
  have h := tendsto_chain_scaled s
    (fun t => by rw [sv_add_eq_quadForm]; exact quadForm_nonneg t)
  rw [sv_add_eq_quadForm] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_box s] with k hk
  have he : (fun i => s i / Real.sqrt k) = (Real.sqrt k)⁻¹ • s := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [he, scaled, Set.indicator_of_mem hk]

/-- Uniform Gaussian domination of the scaled integrand. -/
theorem norm_scaled_le (k : ℕ) (hk : 0 < k) (s : Fin 9 → ℝ) :
    ‖scaled k s‖ ≤ Real.exp (-decayRate * ∑ i : Fin 9, s i ^ 2) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  by_cases h : (Real.sqrt k)⁻¹ • s ∈ box
  · rw [scaled, Set.indicator_of_mem h]
    have hb : ∀ i, |((Real.sqrt k)⁻¹ • s) i| ≤ Real.pi := by
      intro i
      rw [box, Set.mem_univ_pi] at h
      exact abs_le.mpr (h i)
    have hsum : ∑ i, ((Real.sqrt k)⁻¹ • s) i ^ 2 = (k : ℝ)⁻¹ * ∑ i, s i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    have hexp : -(decayRate * (k : ℝ) * ((k : ℝ)⁻¹ * ∑ i, s i ^ 2)) =
        -decayRate * ∑ i : Fin 9, s i ^ 2 := by
      field_simp
    have hn := norm_chain_le ((Real.sqrt k)⁻¹ • s) hb k
    rw [hsum, hexp] at hn
    exact hn
  · rw [scaled, Set.indicator_of_notMem h, norm_zero]
    exact (Real.exp_pos _).le

theorem aestronglyMeasurable_scaled (k : ℕ) :
    MeasureTheory.AEStronglyMeasurable (scaled k) MeasureTheory.volume := by
  have hm : Measurable (scaled k) :=
    ((continuous_chain k 0).measurable.indicator measurableSet_box).comp
      (continuous_const_smul (Real.sqrt k)⁻¹).measurable
  exact hm.aestronglyMeasurable

/-- Dominated convergence for the scaled integrals. -/
theorem tendsto_integral_scaled :
    Tendsto (fun k : ℕ => ∫ s : Fin 9 → ℝ, scaled k s) atTop
      (nhds (∫ s : Fin 9 → ℝ, (2 / 5 : ℂ) * (Real.exp (-(quadForm s) / 2) : ℝ))) := by
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun s : Fin 9 → ℝ => Real.exp (-decayRate * ∑ i : Fin 9, s i ^ 2)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall aestronglyMeasurable_scaled
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact Eventually.of_forall (norm_scaled_le k hk)
  · exact integrable_exp_neg_mul_sum_sq decayRate decayRate_pos
  · exact Eventually.of_forall tendsto_scaled

/-- The value of the limiting Gaussian integral, normalised. -/
theorem limit_value :
    ((2 * (Real.pi : ℂ)) ^ 9)⁻¹ *
        ∫ s : Fin 9 → ℝ, (2 / 5 : ℂ) * (Real.exp (-(quadForm s) / 2) : ℝ) =
      (limitConstant : ℂ) := by
  rw [MeasureTheory.integral_const_mul, integral_complex_ofReal, integral_exp_neg_quadForm]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hP : (2 * Real.pi) ^ ((9 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h2pi _).ne'
  have h9 : (2 * Real.pi) ^ 9 =
      (2 * Real.pi) ^ ((9 : ℝ) / 2) * (2 * Real.pi) ^ ((9 : ℝ) / 2) := by
    rw [← Real.rpow_add h2pi, ← Real.rpow_natCast]
    congr 1
    norm_num
  have hn : (2 * Real.pi) ^ (-((9 : ℝ) / 2)) = ((2 * Real.pi) ^ ((9 : ℝ) / 2))⁻¹ :=
    Real.rpow_neg h2pi.le _
  have hreal : ((2 * Real.pi) ^ 9)⁻¹ * (2 / 5 * ((2 * Real.pi) ^ ((9 : ℝ) / 2) *
      Real.sqrt (1600000000000 / 8613))) = limitConstant := by
    rw [limitConstant, hn, h9]
    field_simp
  rw [← hreal]
  push_cast
  ring

/-- The shifted, unnormalised form of the asymptotic law. -/
theorem tendsto_shifted :
    Tendsto (fun k : ℕ =>
        (anagramCount (k + 1) : ℝ) * (k : ℝ) ^ ((9 : ℝ) / 2) / (10 : ℝ) ^ (k + 1))
      atTop (nhds limitConstant) := by
  have key : ∀ k : ℕ,
      (((anagramCount (k + 1) : ℝ) * (k : ℝ) ^ ((9 : ℝ) / 2) / (10 : ℝ) ^ (k + 1) : ℝ) : ℂ) =
        ((2 * (Real.pi : ℂ)) ^ 9)⁻¹ * ∫ s : Fin 9 → ℝ, scaled k s := by
    intro k
    have h10 : (10 : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpi : (2 * (Real.pi : ℂ)) ^ 9 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    rw [integral_scaled, Complex.real_smul, rpow_nine_half _ (Nat.cast_nonneg k)]
    push_cast
    rw [anagramCount_eq_integral k]
    field_simp
  have h1 := tendsto_integral_scaled.const_mul (((2 * (Real.pi : ℂ)) ^ 9)⁻¹)
  rw [limit_value] at h1
  have h2 : Tendsto (fun k : ℕ =>
      (((anagramCount (k + 1) : ℝ) * (k : ℝ) ^ ((9 : ℝ) / 2) / (10 : ℝ) ^ (k + 1) : ℝ) : ℂ))
      atTop (nhds (limitConstant : ℂ)) := h1.congr fun k => (key k).symm
  have h3 := (Complex.continuous_re.tendsto _).comp h2
  simp only [Function.comp_def, Complex.ofReal_re] at h3
  exact h3

/-- Claim C0. As `k → ∞`, `A(k) k^(9/2) / 10^k` tends to `limitConstant`, which satisfies
`1.39551 < limitConstant < 1.39552`. -/
theorem anagramCount_asymptotic :
    Filter.Tendsto
      (fun k : ℕ => (anagramCount k : ℝ) * (k : ℝ) ^ ((9 : ℝ) / 2) / (10 : ℝ) ^ k)
      Filter.atTop (nhds limitConstant) ∧
    1.39551 < limitConstant ∧ limitConstant < 1.39552 := by
  refine ⟨?_, limitConstant_bounds⟩
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have hc : Tendsto (fun k : ℕ => (((k : ℝ) + 1) / k) ^ ((9 : ℝ) / 2)) atTop (nhds 1) := by
    have h1 : Tendsto (fun k : ℕ => 1 + 1 / (k : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    have h2 := h1.rpow_const (p := (9 : ℝ) / 2) (Or.inr (by norm_num))
    rw [add_zero, Real.one_rpow] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    congr 1
    field_simp
  have h := tendsto_shifted.mul hc
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkp : (k : ℝ) ^ ((9 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hk0 _).ne'
  have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  show (anagramCount (k + 1) : ℝ) * (k : ℝ) ^ ((9 : ℝ) / 2) / (10 : ℝ) ^ (k + 1) *
      (((k : ℝ) + 1) / k) ^ ((9 : ℝ) / 2) =
    (anagramCount (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) / (10 : ℝ) ^ (k + 1)
  rw [Real.div_rpow hk1 hk0.le]
  push_cast
  field_simp

end DoublingAnagram
