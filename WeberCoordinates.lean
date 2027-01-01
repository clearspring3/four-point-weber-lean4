module

public import WeberProof

@[expose] public section

namespace Weber
set_option maxHeartbeats 2000000

theorem coordinate_balance (i J n δ a : ℝ)
    (ha : a = (1+n+δ)^2-(1+(1+2*i)^2+(1+2*J)^2+(1+2*n)^2)/4) :
    (1+2*δ)*n = a+i+i^2+J+J^2-2*δ-δ^2 := by
  rw [ha]; ring

theorem plus_range (i J n t a F : ℝ)
    (hn : 0 ≤ n) (ht : 0 ≤ t) (hj : 0 ≤ J)
    (ha : a = (1+n+t)^2-(1+(1+2*i)^2+(1+2*J)^2+(1+2*n)^2)/4)
    (hl : a+(1+(1+2*i)^2)/2 ≤ F)
    (hh : F ≤ 2*(1+n+t)-1-a) : t ≤ J := by
  by_contra! h
  have : (1+2*J)^2 ≥ 1+4*t*(1+2*n+t) := by linarith
  nlinarith [mul_nonneg ht hn]

theorem plus_coordinates (i j n t a : ℝ)
    (ha : a = (1+n+t)^2-(1+(1+2*i)^2+(1+2*(j+t))^2+(1+2*n)^2)/4) :
    let B := 1+2*t
    let w := 1+2*(a+i+i*i+j*(1+j+2*t))
    let h := 1+i+i^2+j^2+2*j*t+j+a+2*t^2+2*t
    B*(1+2*n)=w ∧ B*(1+n+t)=h ∧ 2*h=w+B^2 ∧
    B^2*(2*(1+n+t)-1-a)=B*(w+B*(B-1))-B^2*a := by
  dsimp
  rw [ha]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem minus_coordinates (i j n δ a : ℝ)
    (ha : a = (1+n+δ)^2-(1+(1+2*i)^2+(1+2*(i+j))^2+(1+2*n)^2)/4)
    (hd : δ ≤ 0) (hn : 1+2*n < 2*(1+n+δ)) :
    ∃ t : ℝ, 0 ≤ t ∧
    let B := 1+t
    let x := 4*B
    let d := i+i*i+(i+j)+(i+j)*(i+j)
    let w := x+8*B*B*(a+d)+8*t+6*t*t
    let h := 4+2*t+4*B*B*(a+d)+4*t+3*t*t
    x*(1+2*n)=w ∧ x*(1+n+δ)=h ∧
    x^2*((1+n+δ)^2-a-((1+2*n)-(1+n+δ))^2)=x*x*a+x*x*(1+2*d)+8*t*(2+t) := by
  have h1 : 0 < 1+2*δ := by linarith
  refine ⟨-2*δ/(1+2*δ),div_nonneg (by linarith) h1.le,?_⟩
  dsimp
  rw [ha]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem interpolation_parameter (lo hi F : ℝ) (h : lo ≤ F) (k : F < hi) :
    ∃ r : ℝ, 0 ≤ r ∧ lo+r*hi=(1+r)*F ∧ F-lo=r*(hi-F) := by
  refine ⟨(F-lo)/(hi-F),div_nonneg (sub_nonneg.mpr h) (sub_pos.mpr k).le,?_,?_⟩
  · have := sub_pos.mpr k
    field_simp
    ring
  · rw [div_mul_cancel₀ _ (sub_pos.mpr k).ne']
end Weber
#print axioms Weber.plus_range
#print axioms Weber.minus_coordinates
