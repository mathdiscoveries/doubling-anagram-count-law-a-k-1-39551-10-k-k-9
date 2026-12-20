/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoublingAnagram.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw

/-! # Gaussian integral and constants for `DoublingAnagram` -/

@[expose] public section

namespace DoublingAnagram

/-- The quadratic form of `covMatrix` on `ℝ⁹`. -/
noncomputable def quadForm (t : Fin 9 → ℝ) : ℝ :=
  ∑ i : Fin 9, ∑ j : Fin 9, (covMatrix i j : ℝ) * t i * t j

/-- Unit lower-triangular factor `L` of the decomposition `covMatrix = L D Lᵀ`. -/
def ldlL : Matrix (Fin 9) (Fin 9) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0;
    -5/8, 1, 0, 0, 0, 0, 0, 0, 0;
    -1/4, -50/151, 1, 0, 0, 0, 0, 0, 0;
    0, -24/151, -15/233, 1, 0, 0, 0, 0, 0;
    -1/4, -10/151, -239/466, -33/1000, 1, 0, 0, 0, 0;
    -3/8, -55/151, -91/233, -69/1000, -67/381, 1, 0, 0, 0;
    0, -16/151, -171/466, -591/1000, -691/2667, -674/1753, 1, 0, 0;
    1/4, 10/151, 44/233, -43/200, -215/2667, -787/1753, -9299/23608, 1, 0;
    0, -16/151, -10/233, -11/100, -370/889, -324/1753, -8719/11804, -14874/18851, 1]

/-- Diagonal factor `D` of the decomposition `covMatrix = L D Lᵀ`. -/
def ldlD : Fin 9 → ℚ :=
  ![2/25, 151/800, 233/1510, 50/233, 2667/20000, 1753/15240, 5902/61355, 56553/472160,
    5742/94255]

/-- Entrywise `L D Lᵀ` decomposition of `covMatrix`, indexed by pairs (kernel computation). -/
theorem covMatrix_eq_ldl_pair : ∀ p : Fin 9 × Fin 9,
    covMatrix p.1 p.2 = ∑ k : Fin 9, ldlL p.1 k * ldlD k * ldlL p.2 k := by
  decide +kernel

/-- Entrywise `L D Lᵀ` decomposition of `covMatrix`. -/
theorem covMatrix_eq_ldl (i j : Fin 9) :
    covMatrix i j = ∑ k : Fin 9, ldlL i k * ldlD k * ldlL j k :=
  covMatrix_eq_ldl_pair (i, j)

/-- `covMatrix` as the matrix product `L * diagonal D * Lᵀ`. -/
theorem covMatrix_eq_mul :
    covMatrix = ldlL * Matrix.diagonal ldlD * Matrix.transpose ldlL := by
  ext i j
  rw [covMatrix_eq_ldl, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

/-- `ldlL` vanishes above the diagonal, indexed by pairs (kernel computation). -/
theorem ldlL_upper_zero_pair : ∀ p : Fin 9 × Fin 9, p.1 < p.2 → ldlL p.1 p.2 = 0 := by
  decide +kernel

/-- `ldlL` has unit diagonal (kernel computation). -/
theorem ldlL_diag : ∀ i : Fin 9, ldlL i i = 1 := by
  decide +kernel

/-- `ldlL` is lower triangular. -/
theorem ldlL_isLowerTriangular : ldlL.IsLowerTriangular := by
  intro i j h
  exact ldlL_upper_zero_pair (i, j) h

/-- `ldlL` has determinant one. -/
theorem ldlL_det : ldlL.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular ldlL ldlL_isLowerTriangular]
  simp only [ldlL_diag, Finset.prod_const_one]

/-- The product of the diagonal factor (kernel computation). -/
theorem ldlD_prod : ∏ k : Fin 9, ldlD k = 8613 / 1600000000000 := by
  decide +kernel

/-- The diagonal factor is positive (kernel computation). -/
theorem ldlD_pos : ∀ k : Fin 9, 0 < ldlD k := by
  decide +kernel

/-- Claim C2 (covariance determinant). -/
theorem covMatrix_det : covMatrix.det = 8613 / 1600000000000 := by
  rw [covMatrix_eq_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ldlL_det,
    Matrix.det_diagonal, one_mul, mul_one, ldlD_prod]

/-- Diagonalization of a quadratic form from an entrywise `L D Lᵀ` identity. -/
theorem quad_sum_eq_of_ldl {n : ℕ} (C L : Fin n → Fin n → ℝ) (D : Fin n → ℝ)
    (h : ∀ i j, C i j = ∑ k, L i k * D k * L j k) (t : Fin n → ℝ) :
    ∑ i, ∑ j, C i j * t i * t j = ∑ k, D k * (∑ i, L i k * t i) ^ 2 := by
  simp_rw [h, sq, Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The diagonalizing coordinates `y = Lᵀ t` of `quadForm`. -/
noncomputable def ldlY (t : Fin 9 → ℝ) (k : Fin 9) : ℝ :=
  ∑ i : Fin 9, (ldlL i k : ℝ) * t i

/-- `quadForm` in the diagonalizing coordinates. -/
theorem quadForm_eq (t : Fin 9 → ℝ) :
    quadForm t = ∑ k : Fin 9, (ldlD k : ℝ) * ldlY t k ^ 2 := by
  unfold quadForm ldlY
  refine quad_sum_eq_of_ldl _ _ _ (fun i j => ?_) t
  exact_mod_cast covMatrix_eq_ldl i j

/-- The covariance quadratic form is nonnegative. -/
theorem quadForm_nonneg (t : Fin 9 → ℝ) : 0 ≤ quadForm t := by
  rw [quadForm_eq]
  refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (sq_nonneg _)
  exact_mod_cast (ldlD_pos k).le

/-- The real matrix `Lᵀ`, sending `t` to the diagonalizing coordinates `ldlY t`. -/
noncomputable def ldlLTr : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.transpose (ldlL.map fun x : ℚ => (x : ℝ))

/-- `ldlLTr` has determinant one. -/
theorem ldlLTr_det : ldlLTr.det = 1 := by
  rw [ldlLTr, Matrix.det_transpose, ← Rat.cast_det, ldlL_det, Rat.cast_one]

/-- `ldlLTr` acts as `ldlY`. -/
theorem toLin'_ldlLTr (t : Fin 9 → ℝ) : Matrix.toLin' ldlLTr t = ldlY t := by
  funext k
  rw [Matrix.toLin'_apply, Matrix.mulVec_apply_eq_sum]
  rfl

/-- The linear change of variables `t ↦ Lᵀ t` preserves Lebesgue measure. -/
theorem map_toLin'_ldlLTr :
    MeasureTheory.Measure.map (Matrix.toLin' ldlLTr) MeasureTheory.volume =
      (MeasureTheory.volume : MeasureTheory.Measure (Fin 9 → ℝ)) := by
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [ldlLTr_det]; norm_num), ldlLTr_det]
  simp

/-- The diagonal Gaussian integrand in the coordinates `y`. -/
noncomputable def diagGauss (y : Fin 9 → ℝ) : ℝ :=
  Real.exp (-(∑ k : Fin 9, (ldlD k : ℝ) * y k ^ 2) / 2)

/-- `diagGauss` is continuous. -/
theorem continuous_diagGauss : Continuous diagGauss := by
  unfold diagGauss
  fun_prop

/-- `diagGauss` as a product of one-dimensional Gaussians. -/
theorem diagGauss_eq_prod (y : Fin 9 → ℝ) :
    diagGauss y = ∏ k : Fin 9, Real.exp (-((ldlD k : ℝ) / 2) * y k ^ 2) := by
  rw [diagGauss, ← Real.exp_sum]
  congr 1
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Product of the one-dimensional Gaussian integrals. -/
theorem prod_sqrt_gauss :
    ∏ k : Fin 9, Real.sqrt (Real.pi / ((ldlD k : ℝ) / 2)) =
      (2 * Real.pi) ^ ((9 : ℝ) / 2) * Real.sqrt (1600000000000 / 8613) := by
  have hD : ∀ k, (0 : ℝ) < (ldlD k : ℝ) := fun k => by exact_mod_cast ldlD_pos k
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hprod : ∏ k : Fin 9, (ldlD k : ℝ) = 8613 / 1600000000000 := by
    rw [← Rat.cast_prod, ldlD_prod]
    norm_num
  have h1 : ∀ k : Fin 9, Real.sqrt (Real.pi / ((ldlD k : ℝ) / 2)) =
      (2 * Real.pi / (ldlD k : ℝ)) ^ (1 / (2 : ℝ)) := by
    intro k
    rw [Real.sqrt_eq_rpow]
    congr 1
    field_simp
  have h2 : ∏ k : Fin 9, (2 * Real.pi / (ldlD k : ℝ)) =
      (2 * Real.pi) ^ 9 * (1600000000000 / 8613) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hprod]
    ring
  rw [Finset.prod_congr rfl fun k _ => h1 k,
    Real.finsetProd_rpow Finset.univ (fun k => 2 * Real.pi / (ldlD k : ℝ))
      (fun k _ => (div_pos (by positivity) (hD k)).le) (1 / 2),
    h2, Real.mul_rpow (by positivity) (by norm_num), ← Real.sqrt_eq_rpow (1600000000000 / 8613)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpi]
  congr 1
  norm_num

/-- Gaussian integral of the diagonal form. -/
theorem integral_diagGauss :
    ∫ y : Fin 9 → ℝ, diagGauss y =
      (2 * Real.pi) ^ ((9 : ℝ) / 2) * Real.sqrt (1600000000000 / 8613) := by
  calc ∫ y : Fin 9 → ℝ, diagGauss y
      = ∫ y : Fin 9 → ℝ, ∏ k : Fin 9, Real.exp (-((ldlD k : ℝ) / 2) * y k ^ 2) := by
        simp_rw [diagGauss_eq_prod]
    _ = ∏ k : Fin 9, ∫ x : ℝ, Real.exp (-((ldlD k : ℝ) / 2) * x ^ 2) :=
        MeasureTheory.integral_fintype_prod_volume_eq_prod
          (fun k x => Real.exp (-((ldlD k : ℝ) / 2) * x ^ 2))
    _ = ∏ k : Fin 9, Real.sqrt (Real.pi / ((ldlD k : ℝ) / 2)) := by
        simp_rw [integral_gaussian]
    _ = _ := prod_sqrt_gauss

/-- Gaussian integral of the covariance quadratic form. -/
theorem integral_exp_neg_quadForm :
    ∫ t : Fin 9 → ℝ, Real.exp (-(quadForm t) / 2) =
      (2 * Real.pi) ^ ((9 : ℝ) / 2) * Real.sqrt (1600000000000 / 8613) := by
  have hfun : (fun t : Fin 9 → ℝ => Real.exp (-(quadForm t) / 2)) =
      fun t => diagGauss (Matrix.toLin' ldlLTr t) := by
    funext t
    rw [toLin'_ldlLTr, quadForm_eq]
    rfl
  have hφ : AEMeasurable (Matrix.toLin' ldlLTr) MeasureTheory.volume :=
    (LinearMap.continuous_of_finiteDimensional _).measurable.aemeasurable
  have hf : MeasureTheory.AEStronglyMeasurable diagGauss
      (MeasureTheory.Measure.map (Matrix.toLin' ldlLTr) MeasureTheory.volume) :=
    continuous_diagGauss.aestronglyMeasurable
  rw [hfun, ← MeasureTheory.integral_map hφ hf, map_toLin'_ldlLTr, integral_diagGauss]

/-- An isotropic Gaussian on `ℝ⁹` is integrable. -/
theorem integrable_exp_neg_mul_sum_sq (c : ℝ) (hc : 0 < c) :
    MeasureTheory.Integrable (fun t : Fin 9 → ℝ => Real.exp (-c * ∑ i : Fin 9, t i ^ 2)) := by
  have h : (fun t : Fin 9 → ℝ => Real.exp (-c * ∑ i : Fin 9, t i ^ 2)) =
      fun t => ∏ i : Fin 9, Real.exp (-c * t i ^ 2) := by
    funext t
    rw [Finset.mul_sum, Real.exp_sum]
  rw [h]
  exact MeasureTheory.Integrable.fintype_prod (f := fun _ x => Real.exp (-c * x ^ 2))
    fun _ => integrable_exp_neg_mul_sq hc

/-- `(2π)^(-9/2)` squared is `((2π)^9)⁻¹`. -/
theorem two_pi_rpow_sq : ((2 * Real.pi) ^ (-((9 : ℝ) / 2))) ^ 2 = ((2 * Real.pi) ^ 9)⁻¹ := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [← Real.rpow_natCast ((2 * Real.pi) ^ (-((9 : ℝ) / 2))) 2, ← Real.rpow_mul hpi,
    ← Real.rpow_natCast (2 * Real.pi) 9, ← Real.rpow_neg hpi]
  congr 1
  push_cast
  ring

/-- The square of `limitConstant` as a rational function of `π`. -/
theorem limitConstant_sq :
    limitConstant ^ 2 = 4 / 25 * (1600000000000 / 8613) / (2 * Real.pi) ^ 9 := by
  have h2 : Real.sqrt (1600000000000 / 8613) ^ 2 = 1600000000000 / 8613 :=
    Real.sq_sqrt (by norm_num)
  unfold limitConstant
  rw [mul_pow, mul_pow, two_pi_rpow_sq, h2]
  ring

/-- `limitConstant` is positive. -/
theorem limitConstant_pos : 0 < limitConstant := by
  unfold limitConstant
  positivity

/-- Strict bounds on the limiting constant for the count law. -/
theorem limitConstant_bounds : 1.39551 < limitConstant ∧ limitConstant < 1.39552 := by
  have hpi9 : (0 : ℝ) < (2 * Real.pi) ^ 9 := by positivity
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 limitConstant_pos.le
    rw [limitConstant_sq, lt_div_iff₀ hpi9]
    have h := Real.pi_lt_d20
    calc (1.39551 : ℝ) ^ 2 * (2 * Real.pi) ^ 9
        < 1.39551 ^ 2 * (2 * 3.14159265358979323847) ^ 9 := by gcongr
      _ < 4 / 25 * (1600000000000 / 8613) := by norm_num
  · apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [limitConstant_sq, div_lt_iff₀ hpi9]
    have h := Real.pi_gt_d20
    calc 4 / 25 * (1600000000000 / 8613 : ℝ)
        < 1.39552 ^ 2 * (2 * 3.14159265358979323846) ^ 9 := by norm_num
      _ < 1.39552 ^ 2 * (2 * Real.pi) ^ 9 := by gcongr

end DoublingAnagram
