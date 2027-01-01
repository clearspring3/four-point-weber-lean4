module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped RealInnerProductSpace
namespace Weber
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem opposite_edges (x y z u W : V)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hu : ‖u‖ = 1)
    (hw : x+y+z+u = W+W) :
    ⟪x-W,y-W⟫ = ⟪z-W,u-W⟫ := by
  have h : x+y-W = W-(z+u) := by
    rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, sub_eq_iff_eq_add, ← add_assoc]
    exact hw
  have hn : ‖x+y-W‖^2 = ‖z+u-W‖^2 := by rw [h, norm_sub_rev]
  simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_left, hx, hy, hz, hu] at hn
  simp only [inner_sub_left, inner_sub_right, real_inner_comm y W, real_inner_comm u W]
  linarith

theorem diagonal (x W : V) (t : ℝ) (hx : ‖x‖ = 1) :
    t*‖x-W‖^2 = ‖x-t • W‖^2 - (1-t)*(1-t*‖W‖^2) := by
  simp only [norm_sub_sq_real, hx, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

theorem projection (x W : V) (t : ℝ) (hx : ‖x‖ = 1) :
    2*t*⟪W,x-W⟫ = 1-t*(2-t)*‖W‖^2-‖x-t • W‖^2 := by
  simp only [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x W,
    norm_sub_sq_real, hx, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

open Finset

theorem weighted_projection (X : Fin 4 → V) (W : V) (t : ℝ)
    (hx : ∀ i, ‖X i‖ = 1) (a : Fin 4 → ℝ)
    (ha : ∀ i, a i * ‖X i-t • W‖^2 = (a i)⁻¹) :
    2*t*⟪W,∑ i, a i • (X i-W)⟫ =
    (1-t*(2-t)*‖W‖^2)*(∑ i, a i) - ∑ i, (a i)⁻¹ := by
  rw [inner_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_right]
  linear_combination a i * projection (X i) W t (hx i) - ha i

theorem weighted_diagonal (X : Fin 4 → V) (W : V) (t : ℝ)
    (hx : ∀ i, ‖X i‖ = 1) (a : Fin 4 → ℝ)
    (ha : ∀ i, a i * ‖X i-t • W‖ = 1) :
    t*(∑ i, (a i)^2 * ‖X i-W‖^2) =
    4 - (1-t)*(1-t*‖W‖^2)*(∑ i, (a i)^2) := by
  rw [mul_sum, mul_sum, show (4:ℝ) = ∑ _i : Fin 4, (1:ℝ) by simp, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h : a i ^ 2 * ‖X i-t • W‖^2 = 1 := by rw [← mul_pow, ha, one_pow]
  linear_combination (a i)^2 * diagonal (X i) W t (hx i) + h

theorem margin (W Y : V) (t S T A2 diag cross : ℝ)
    (hp : 2*t*⟪W,Y⟫ = (1-t*(2-t)*‖W‖^2)*S-T)
    (hd : t*diag = 4-(1-t)*(1-t*‖W‖^2)*A2)
    (hc : ‖Y‖^2 = diag+2*cross) :
    t*(4*t^2*‖W‖^2 - ‖Y + ((1-t)*(S-2)) • W‖^2) =
    4*t^3*‖W‖^2-4+(1-t)*((S-2)*(T-(1-t*‖W‖^2)*S+2*t*‖W‖^2*(1-t))+
      (1-t*‖W‖^2)*A2)-2*t*cross := by
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm W Y,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc]
  linear_combination -hd - (1-t)*(S-2)*hp

set_option maxHeartbeats 800000 in
theorem weighted_cross (Y : Fin 4 → V) (a : Fin 4 → ℝ)
    (h1 : ⟪Y 0,Y 1⟫ = ⟪Y 2,Y 3⟫)
    (h2 : ⟪Y 0,Y 2⟫ = ⟪Y 1,Y 3⟫)
    (h3 : ⟪Y 0,Y 3⟫ = ⟪Y 1,Y 2⟫) :
    ‖∑ i, a i • Y i‖^2 = (∑ i, a i^2 * ‖Y i‖^2) +
    2*(⟪Y 0,Y 1⟫*(a 0*a 1+a 2*a 3) +
       ⟪Y 0,Y 2⟫*(a 0*a 2+a 1*a 3) +
       ⟪Y 0,Y 3⟫*(a 0*a 3+a 1*a 2)) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [Fin.sum_univ_four, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (Y 0) (Y 1), real_inner_comm (Y 0) (Y 2),
    real_inner_comm (Y 0) (Y 3), real_inner_comm (Y 1) (Y 2),
    real_inner_comm (Y 1) (Y 3), real_inner_comm (Y 2) (Y 3)]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [h1,h2,h3]
  ring

theorem shift_sum (X : Fin 4 → V) (W : V) (a : Fin 4 → ℝ) (t : ℝ) :
    (∑ i, a i • (X i - t • W)) - ((1-t)*2) • W =
    (∑ i, a i • (X i - W)) + ((1-t)*((∑ i, a i)-2)) • W := by
  have e (i : Fin 4) : X i - t • W = X i - W + (1-t) • W := by
    rw [sub_smul, one_smul, ← add_sub_assoc, sub_add_cancel]
  simp_rw [e, smul_add, smul_smul]
  rw [sum_add_distrib, ← sum_smul, ← sum_mul, mul_comm (∑ i, a i), mul_sub,
    sub_smul, add_sub_assoc]

theorem vector_margin (X : Fin 4 → V) (W : V) (t : ℝ)
    (hx : ∀ i, ‖X i‖ = 1) (hw : ∑ i, X i = W+W)
    (hn : ∀ i, X i - t • W ≠ 0) :
    let a := fun i => ‖X i - t • W‖⁻¹
    let Y := fun i => X i - W
    let S := ∑ i, a i
    let T := ∑ i, (a i)⁻¹
    t*(4*t^2*‖W‖^2 - ‖(∑ i, a i • (X i-t • W)) - ((1-t)*2) • W‖^2) =
    4*t^3*‖W‖^2-4+(1-t)*((S-2)*(T-(1-t*‖W‖^2)*S+2*t*‖W‖^2*(1-t))+
      (1-t*‖W‖^2)*(∑ i, a i^2))-2*t*
      (⟪Y 0,Y 1⟫*(a 0*a 1+a 2*a 3) +
       ⟪Y 0,Y 2⟫*(a 0*a 2+a 1*a 3) +
       ⟪Y 0,Y 3⟫*(a 0*a 3+a 1*a 2)) := by
  intro a Y S T
  rw [Fin.sum_univ_four] at hw
  have ha (i) : a i * ‖X i-t • W‖ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn i))
  have ha' (i) : a i * ‖X i-t • W‖^2 = (a i)⁻¹ := by
    rw [sq, ← mul_assoc, ha, one_mul]
    exact (inv_inv _).symm
  have h1 := opposite_edges _ _ _ _ W (hx 0) (hx 1) (hx 2) (hx 3) hw
  have h2 := opposite_edges _ _ _ _ W (hx 0) (hx 2) (hx 1) (hx 3)
    (by rw [← hw, add_right_comm (X 0) (X 2)])
  have h3 := opposite_edges _ _ _ _ W (hx 0) (hx 3) (hx 1) (hx 2)
    (by rw [← hw, add_right_comm (X 0) (X 3), add_right_comm (X 0 + X 1) (X 3)])
  rw [shift_sum]
  exact margin W _ t S T _ _ _ (weighted_projection X W t hx a ha')
    (weighted_diagonal X W t hx a ha) (weighted_cross Y a h1 h2 h3)

end Weber
#print axioms Weber.vector_margin
