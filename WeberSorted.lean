module

public import WeberLink

@[expose] public section

namespace Weber
open Finset
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option maxHeartbeats 4000000

theorem sorted_target (X : Four → V) (W : V) (t : ℝ)
    (hx : ∀ i, ‖X i‖ = 1) (hw : ∑ i, X i = W+W)
    (ho : 0 ∈ convexHull ℝ (Set.range X))
    (hr : 0 < ‖W‖) (hr' : ‖W‖ < 1) (ht : 0 < t) (ht' : t < 1)
    (ord : Monotone (fun i => ‖X i-t • W‖)) : Target X W t := by
  obtain ⟨b,hb,sb,mb,zb⟩ := complementary_weights X W hx ho hw
  have bounds (i) : |‖X i-t • W‖-1| ≤ t*‖W‖ := by
    have H := abs_norm_sub_norm_le (X i-t • W) (X i)
    rw [hx,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at H
    exact H
  have tw : t*‖W‖ < 1 := by nlinarith [mul_lt_mul_of_pos_right ht' hr]
  have pos (i) : 0 < ‖X i-t • W‖ := by linarith [(abs_le.mp (bounds i)).1]
  apply all_scales _ _ _ _ _ (pos 0) (ord (show 0 ≤ (1:Four) by decide))
    (ord (show (1:Four) ≤ 2 by decide)) (ord (show (2:Four) ≤ 3 by decide))
    (by linarith [(abs_le.mp (bounds 3)).2])
  intro h hh
  let d := fun i => h*‖X i-t • W‖
  let L := t*‖W‖^2*h^2
  let F := h^2-L
  let A := (1-t)*L
  let C := (1-t)*F
  let K := h^2-A
  let E := F-A
  have hl : 0 < L := by unfold L; positivity
  have hf : 0 < F := by
    have u : t*‖W‖^2 < 1 := by nlinarith [mul_lt_mul_of_pos_right tw hr]
    unfold F L; nlinarith [mul_lt_mul_of_pos_right u (sq_pos_of_pos hh)]
  have hc := mul_nonneg (sub_nonneg.mpr ht'.le) hf.le
  have hd (i) : 0 < d i := mul_pos hh (pos i)
  have od : Monotone d := fun _ _ hij => mul_le_mul_of_nonneg_left (ord hij) hh.le
  have mean : K = (∑ i, d i^2)/4 := by
    have m : ∑ i, ⟪X i,W⟫ = 2*‖W‖^2 := by
      rw [← sum_inner,hw,inner_add_left,real_inner_self_eq_norm_sq,two_mul]
    rw [Fin.sum_univ_four] at m ⊢
    simp only [d,K,A,L,mul_pow,norm_sub_sq_real,hx,real_inner_smul_right,norm_smul,Real.norm_eq_abs,sq_abs]
    linarith only [congrArg (fun r => h^2*t*r) m]
  have moment : ∑ i, b i*d i^2 = E := by
    calc
      _ = h^2*∑ i, b i*‖X i-t • W‖^2 := by
        rw [mul_sum]; apply sum_congr rfl; intro i _; unfold d; ring
      _ = E := by rw [weight_moment X W t hx b sb mb]; unfold E F A L; ring
  have od2 : Monotone (fun i => d i^2) := fun i _ ij => pow_le_pow_left₀ (hd i).le (od ij) _
  have lower : (d 0^2+d 1^2)/2 ≤ E := by
    have m := moment_gap (fun i => d i^2) b hb sb (od2 (by decide)) (od2 (by decide))
    rw [moment] at m
    linarith only [m,mul_nonneg (add_nonneg (hb 2).1 (hb 3).1)
      (sub_nonneg.mpr (od2 (show (1:Four) ≤ 2 by decide)))]
  have upper (i) : F ≤ h^2-A-(d i-h)^2 := by
    have m := pow_le_pow_left₀ (abs_nonneg _) (bounds i) 2
    rw [sq_abs] at m
    unfold F A L d
    linarith only [mul_le_mul_of_nonneg_left m (sq_nonneg h)]
  let Y := fun i => X i-W
  have diag (i) : t*h^2*‖Y i‖^2 = d i^2-C := by
    unfold Y d C F L
    linarith only [congrArg (fun r => h^2*r) (diagonal (X i) W t (hx i))]
  have hw4 := hw
  rw [Fin.sum_univ_four] at hw4
  have e1 := opposite_edges _ _ _ _ W (hx 0) (hx 1) (hx 2) (hx 3) hw4
  have e2 := opposite_edges _ _ _ _ W (hx 0) (hx 2) (hx 1) (hx 3)
    (by rw [← hw4, add_right_comm (X 0) (X 2)])
  have e3 := opposite_edges _ _ _ _ W (hx 0) (hx 3) (hx 1) (hx 2)
    (by rw [← hw4, add_right_comm (X 0) (X 3), add_right_comm (X 0 + X 1) (X 3)])
  obtain ⟨ker,caps,uniq⟩ := gram_data Y d b (t*h^2) C (by positivity) hc hd
    (fun i => (hb i).1) sb zb diag e1 e2 e3
  let g := fun i => t*h^2*⟪Y 0,Y i⟫
  have total : g 1+g 2+g 3 = -(E-C) := by
    have sy : Y 0+Y 1+Y 2+Y 3 = -(W+W) := by
      unfold Y
      rw [show X 0-W+(X 1-W)+(X 2-W)+(X 3-W) = X 0+X 1+X 2+X 3-(W+W)-(W+W) by abel,
        hw4,sub_self,zero_sub]
    have u := congrArg (fun v => ⟪Y 0,v⟫) sy
    simp only [inner_add_right,inner_neg_right,real_inner_self_eq_norm_sq,real_inner_comm W (Y 0)] at u
    have v := diag 0
    unfold g E C F A L
    unfold C F L d at v
    unfold Y at u v ⊢
    linarith only [v,congrArg (fun r => t*h^2*r) u,congrArg (fun r => h^2*r) (projection (X 0) W t (hx 0))]
  let s : Frame := ⟨d,b,C,E,K,g 1,g 2,g 3,hd,od,fun i => (hb i).1,fun i => (hb i).2,
    sb,moment,mean,by linarith only [lower,od2 (show (0:Four) ≤ 1 by decide)],
    by unfold E K F; linarith only [hl],hc,total,ker,caps,uniq⟩
  obtain ⟨J,hj,concl⟩ := link X W t h L A F hx hw ht hh rfl rfl rfl s (fun _ => rfl) rfl rfl rfl
  rw [Fin.sum_univ_four] at mean
  have ea : h^2-(d 0^2+d 1^2+d 2^2+d 3^2)/4=A := by rw [← mean]; unfold K; ring
  change Realizes _ (d 0) (d 1) (d 2) (d 3) h (h^2-(d 0^2+d 1^2+d 2^2+d 3^2)/4)
  rw [ea]
  refine ⟨s,L,F,J,⟨hh,mul_pos (sub_pos.mpr ht') hl,hl,rfl,?_,?_,?_,hj⟩,
    rfl,rfl,rfl,rfl,?_,?_,upper 3,concl⟩
  · unfold F; ring
  · change L*C=A*F; unfold C A; ring
  · change K=h*h-A; unfold K; ring
  · unfold E at lower; linarith only [lower]
  · linarith only [upper 0]
end Weber
#print axioms Weber.sorted_target
