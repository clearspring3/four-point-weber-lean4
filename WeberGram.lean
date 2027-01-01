module

public import WeberRows
public import WeberProof
public import WeberWeights
public import WeberVector

@[expose] public section

namespace Weber
open Finset
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem gram_data (Y : Four → V) (d b : Four → ℝ) (k C : ℝ)
    (hk : 0 < k) (hc : 0 ≤ C) (hd : ∀ i, 0 < d i)
    (hb : ∀ i, 0 ≤ b i) (sb : ∑ i, b i = 1) (hm : ∑ i, b i • Y i = 0)
    (diag : ∀ i, k*‖Y i‖^2 = d i^2-C)
    (e1 : ⟪Y 0,Y 1⟫ = ⟪Y 2,Y 3⟫)
    (e2 : ⟪Y 0,Y 2⟫ = ⟪Y 1,Y 3⟫)
    (e3 : ⟪Y 0,Y 3⟫ = ⟪Y 1,Y 2⟫) :
    let A := k*⟪Y 0,Y 1⟫
    let B := k*⟪Y 0,Y 2⟫
    let D := k*⟪Y 0,Y 3⟫
    (∀ i, A*b (pair0 i)+B*b (pair1 i)+D*b (pair2 i) = -(d i^2-C)*b i) ∧
    (∀ i, (0 ≤ d i*d (pair0 i)-C ∧ A ≤ d i*d (pair0 i)-C) ∧
    (0 ≤ d i*d (pair1 i)-C ∧ B ≤ d i*d (pair1 i)-C) ∧
    (0 ≤ d i*d (pair2 i)-C ∧ D ≤ d i*d (pair2 i)-C)) ∧
    (0 < A → B ≤ 0 ∧ D ≤ 0) ∧ (0 < B → D ≤ 0) := by
  intro A B D
  have ge (i) : C ≤ d i^2 := sub_nonneg.mp ((diag i) ▸ (show 0 ≤ k*‖Y i‖^2 by positivity))
  have cap (i j) := gram_cap (d i) (d j) C (k*⟪Y i,Y j⟫) (hd i) (hd j) hc (ge i) (ge j)
    (by
      rw [← diag,← diag,mul_pow]
      have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (Y i) (Y j)) 2
      rw [sq_abs,mul_pow] at h
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg k)])
  have p1 (i : Four) : k*⟪Y i,Y (pair0 i)⟫ = A := by
    fin_cases i 
    · change k*⟪Y 0,Y 1⟫ = k*⟪Y 0,Y 1⟫
      rfl
    · change k*⟪Y 1,Y 0⟫ = k*⟪Y 0,Y 1⟫
      rw [real_inner_comm (Y 0) (Y 1)]
    · change k*⟪Y 2,Y 3⟫ = k*⟪Y 0,Y 1⟫
      rw [e1]
    · change k*⟪Y 3,Y 2⟫ = k*⟪Y 0,Y 1⟫
      rw [real_inner_comm (Y 2) (Y 3),e1]
  have p2 (i : Four) : k*⟪Y i,Y (pair1 i)⟫ = B := by
    fin_cases i 
    · change k*⟪Y 0,Y 2⟫ = k*⟪Y 0,Y 2⟫
      rfl
    · change k*⟪Y 1,Y 3⟫ = k*⟪Y 0,Y 2⟫
      rw [e2]
    · change k*⟪Y 2,Y 0⟫ = k*⟪Y 0,Y 2⟫
      rw [real_inner_comm (Y 0) (Y 2)]
    · change k*⟪Y 3,Y 1⟫ = k*⟪Y 0,Y 2⟫
      rw [real_inner_comm (Y 1) (Y 3),e2]
  have p3 (i : Four) : k*⟪Y i,Y (pair2 i)⟫ = D := by
    fin_cases i 
    · change k*⟪Y 0,Y 3⟫ = k*⟪Y 0,Y 3⟫
      rfl
    · change k*⟪Y 1,Y 2⟫ = k*⟪Y 0,Y 3⟫
      rw [e3]
    · change k*⟪Y 2,Y 1⟫ = k*⟪Y 0,Y 3⟫
      rw [real_inner_comm (Y 1) (Y 2),e3]
    · change k*⟪Y 3,Y 0⟫ = k*⟪Y 0,Y 3⟫
      rw [real_inner_comm (Y 0) (Y 3)]
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [← p1 i,← p2 i,← p3 i,← diag]
    have u := gram_kernel Y b hm i
    rw [Fin.sum_univ_four] at u
    have H := congrArg (fun z => k*z) u
    fin_cases i <;> simp [-mul_eq_zero,pair0,pair1,pair2,real_inner_self_eq_norm_sq] at H ⊢ <;> linarith only [H]
  · intro i
    rw [← p1 i,← p2 i,← p3 i]
    exact ⟨cap _ _,cap _ _,cap _ _⟩
  · rw [Fin.sum_univ_four] at sb hm
    have pos (j : Four) (h : 0 < k*⟪Y 0,Y j⟫) := pos_of_mul_pos_right h hk.le
    refine ⟨fun a => ⟨le_of_not_gt fun b' => ?_,le_of_not_gt fun c => ?_⟩,fun b' => le_of_not_gt fun c => ?_⟩
    · apply exclude_positive_cross (Y 0) (Y 3) (Y 1) (Y 2) _ _ _ _ (hb 0) (hb 3) (hb 1) (hb 2) (by linarith only [sb])
        (by rw [← hm] <;> ac_rfl) (pos 1 a) (pos 2 b')
      · rw [real_inner_comm (Y 1) (Y 3)]; rw [← e2]; exact pos _ b'
      · rw [real_inner_comm (Y 2) (Y 3)]; rw [← e1]; exact pos _ a
    · apply exclude_positive_cross (Y 0) (Y 2) (Y 1) (Y 3) _ _ _ _ (hb 0) (hb 2) (hb 1) (hb 3) (by linarith only [sb])
        (by rw [← hm] <;> ac_rfl) (pos 1 a) (pos 3 c)
      · rw [real_inner_comm (Y 1) (Y 2)]; rw [← e3]; exact pos _ c
      · rw [← e1]; exact pos _ a
    · apply exclude_positive_cross (Y 0) (Y 1) (Y 2) (Y 3) _ _ _ _ (hb 0) (hb 1) (hb 2) (hb 3) (by linarith only [sb])
        (by rw [← hm] <;> ac_rfl) (pos 2 b') (pos 3 c)
      · rw [← e3]; exact pos _ c
      · rw [← e2]; exact pos _ b'
end Weber
#print axioms Weber.gram_data
