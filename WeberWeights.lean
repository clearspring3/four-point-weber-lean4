module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped RealInnerProductSpace
namespace Weber
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Finset

theorem original_weights (X : Fin 4 → V) (ho : 0 ∈ convexHull ℝ (Set.range X)) :
    ∃ a : Fin 4 → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧ ∑ i, a i • X i = 0 := by
  apply mem_convexHull_iff.mp ho {x | ∃ a : Fin 4 → ℝ, (∀ i, 0 ≤ a i) ∧
    ∑ i, a i = 1 ∧ ∑ i, a i • X i = x}
  · rintro _ ⟨i,rfl⟩
    refine ⟨fun j => if j = i then 1 else 0, ?_, ?_, ?_⟩
    · intro j
      by_cases h : j = i <;> simp [h]
    · simp
    · simp [ite_smul]
  · rintro _ ⟨a,ha,sa,rfl⟩ _ ⟨b,hb,sb,rfl⟩ u v hu hv huv
    refine ⟨fun i => u*a i+v*b i, fun i => add_nonneg
      (mul_nonneg hu (ha i)) (mul_nonneg hv (hb i)), ?_, ?_⟩
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, sa, sb, mul_one, mul_one, huv]
    · simp only [add_smul, mul_smul, sum_add_distrib, smul_sum]

theorem half_bound (X : Fin 4 → V) (hx : ∀ i, ‖X i‖ = 1)
    (a : Fin 4 → ℝ) (ha : ∀ i, 0 ≤ a i) (sa : ∑ i, a i = 1)
    (za : ∑ i, a i • X i = 0) (i : Fin 4) : a i ≤ 1/2 := by
  have h := sum_erase_add _ (fun j => a j • X j) (mem_univ i)
  rw [za] at h
  have g := norm_sum_le (univ.erase i) (fun j => a j • X j)
  rw [eq_neg_of_add_eq_zero_left h, norm_neg] at g
  simp only [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_nonneg (ha _)] at g
  have k := sum_erase_add _ a (mem_univ i)
  linarith

theorem complementary_weights (X : Fin 4 → V) (W : V)
    (hx : ∀ i, ‖X i‖ = 1) (ho : 0 ∈ convexHull ℝ (Set.range X))
    (hw : ∑ i, X i = W+W) :
    ∃ b : Fin 4 → ℝ, (∀ i, b i ∈ Set.Icc (0:ℝ) (1/2)) ∧
    ∑ i, b i = 1 ∧ ∑ i, b i • X i = W ∧ ∑ i, b i • (X i-W) = 0 := by
  obtain ⟨a,ha,sa,za⟩ := original_weights X ho
  let b := fun i => 1/2 - a i
  have sb : ∑ i, b i = 1 := by
    unfold b
    rw [sum_sub_distrib, sa]
    norm_num
  have mb : ∑ i, b i • X i = W := by
    unfold b
    simp_rw [sub_smul]
    rw [sum_sub_distrib, za, sub_zero, ← smul_sum, hw, ← two_smul ℝ, smul_smul]
    norm_num
  refine ⟨b, fun i => ⟨sub_nonneg.mpr (half_bound X hx a ha sa za i),
    sub_le_self _ (ha i)⟩, sb, mb, ?_⟩
  simp_rw [smul_sub]
  rw [sum_sub_distrib, mb, ← sum_smul, sb, one_smul, sub_self]

theorem weight_moment (X : Fin 4 → V) (W : V) (t : ℝ)
    (hx : ∀ i, ‖X i‖ = 1) (b : Fin 4 → ℝ) (sb : ∑ i, b i = 1)
    (mb : ∑ i, b i • X i = W) :
    ∑ i, b i * ‖X i - t • W‖^2 = 1-t*(2-t)*‖W‖^2 := by
  have h : ∑ i, b i * ⟪X i,W⟫ = ‖W‖^2 := by
    simp_rw [← real_inner_smul_left]
    rw [← sum_inner, mb, real_inner_self_eq_norm_sq]
  simp only [norm_sub_sq_real, hx, one_pow, real_inner_smul_right, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  calc
    _ = ∑ i, (b i * (1+t^2*‖W‖^2) - 2*t*(b i * ⟪X i,W⟫)) := by
      apply sum_congr rfl
      intros
      ring
    _ = _ := by rw [sum_sub_distrib, ← sum_mul, ← mul_sum, sb, h]; ring

theorem strict_radius (X : Fin 4 → V) (W : V)
    (hx : ∀ i, ‖X i‖ = 1) (ho : 0 ∈ convexHull ℝ (Set.range X))
    (hw : ∑ i, X i = W+W) (hn : ∀ i, X i ≠ W) : ‖W‖ < 1 := by
  obtain ⟨b,hb,sb,mb,_⟩ := complementary_weights X W hx ho hw
  have he := weight_moment X W 1 hx b sb mb
  simp only [one_smul] at he
  have hi : ∃ i, 0 < b i := by
    by_contra! h
    have h0 := sum_nonpos (s := univ) (fun i _ => h i)
    linarith
  obtain ⟨i,hi⟩ := hi
  have hp : 0 < ∑ j, b j * ‖X j-W‖^2 := by
    apply sum_pos'
    · exact fun j _ => mul_nonneg (hb j).1 (sq_nonneg _)
    · exact ⟨i, mem_univ _, mul_pos hi (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hn i))) _)⟩
  nlinarith [norm_nonneg W]

theorem gram_kernel (Y : Fin 4 → V) (b : Fin 4 → ℝ)
    (hm : ∑ i, b i • Y i = 0) (i : Fin 4) :
    ∑ j, b j * ⟪Y i,Y j⟫ = 0 := by
  simp_rw [← real_inner_smul_right]
  rw [← inner_sum, hm, inner_zero_right]

theorem moment_gap (d b : Fin 4 → ℝ)
    (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) (1/2)) (sb : ∑ i, b i = 1)
    (h01 : d 0 ≤ d 1) (h23 : d 2 ≤ d 3) :
    (b 2+b 3)*(d 2-d 1) ≤ (∑ i, b i*d i) - (d 0+d 1)/2 := by
  rw [Fin.sum_univ_four] at sb ⊢
  have h := mul_nonneg (sub_nonneg.mpr (hb 0).2) (sub_nonneg.mpr h01)
  have k := mul_nonneg (hb 3).1 (sub_nonneg.mpr h23)
  linarith only [h,k,congrArg (fun u => u*d 1) sb]

end Weber
#print axioms Weber.strict_radius
#print axioms Weber.moment_gap

namespace Weber
open Finset
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem exclude_positive_cross (x y z w : V) (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=1)
    (hm : a • x + b • y + c • z + d • w = 0)
    (hxz : 0 < ⟪x,z⟫) (hxw : 0 < ⟪x,w⟫)
    (hyz : 0 < ⟪y,z⟫) (hyw : 0 < ⟪y,w⟫) : False := by
  have h : a • x + b • y = -(c • z + d • w) := by
    exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hm)
  have pos (u v s t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u+v)
      (hs : 0 < s) (ht : 0 < t) : 0 < u*s+v*t := by
    rcases lt_or_eq_of_le hu with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos h hs) (mul_nonneg hv ht.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hu hs.le) (mul_pos (by linarith) ht)
  have h1 : 0 < a+b := by
    by_contra! hn
    have e := congrArg (fun u => ⟪x,u⟫) hm
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at e
    rw [show a=0 by linarith, show b=0 by linarith] at e
    linarith only [e, pos c d _ _ hc hd (by linarith) hxz hxw]
  have hz := pos a b _ _ ha hb h1 hxz hyz
  have hw := pos a b _ _ ha hb h1 hxw hyw
  have h2 : 0 < c+d := by
    by_contra! hn
    rw [show c=0 by linarith, show d=0 by linarith, zero_smul, zero_smul,
      zero_add, neg_zero] at h
    have e := congrArg (fun u => ⟪u,z⟫) h
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at e
    linarith
  have he : ⟪a • x+b • y,c • z+d • w⟫ ≤ 0 := by
    rw [h, inner_neg_left, real_inner_self_eq_norm_sq]
    exact neg_nonpos.mpr (sq_nonneg _)
  simp only [inner_add_right, real_inner_smul_right, inner_add_left, real_inner_smul_left] at he
  simp only [← mul_add] at he
  exact (not_lt.mpr he) (pos c d _ _ hc hd h2 hz hw)
end Weber

#print axioms Weber.exclude_positive_cross
