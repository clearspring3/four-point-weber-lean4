module

public import WeberProof
public import WeberEndpoint

@[expose] public section

namespace Weber
theorem endpoint_difficult (x z y w k : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hxz : x ≤ z) (hy : 1 < y) (hyw : y ≤ w)
    (hk : k = (x^2+z^2+y^2+w^2)/4) (hlt : k < y*w) :
    2*(k-1)*x*(1/y-y) ≤ 2*(k-y*w)+(y*w-x*z)*k/(x*z*(y*w)) := by
  have hy0 : 0 < y := by linarith
  have hz := hx.trans_le hxz
  have hw := hy0.trans_le hyw
  have h4 : w/y < 4 := by
    rw [div_lt_iff₀ hy0]
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hw.le, sq_nonneg x, sq_nonneg z]
  have h7 : z/y < 7/4 := by
    rw [div_lt_iff₀ hy0]
    by_contra! h
    nlinarith [sq_nonneg (w-2*y), sq_nonneg x, mul_nonneg
      (sub_nonneg.mpr h) (show 0 ≤ z+7/4*y by positivity)]
  have hh := endpoint_quadratic (x/y) (z/y) (w/y) (k/y^2) (y^2)
    (by positivity) ((div_le_one hy0).mpr (by linarith))
    (div_le_div_of_nonneg_right hxz hy0.le) h7 ((one_le_div hy0).mpr hyw) h4
    (by rw [hk]; field_simp)
  have id : 2*((k/y^2)*(x/y)*(y^2)^2-(w/y+x/y-k/y^2*(1-x/y))*y^2+x/y+
      (w/y-x/y*(z/y))*(k/y^2)/(2*(x/y)*(z/y)*(w/y))) =
      2*(k-y*w)+(y*w-x*z)*k/(x*z*(y*w))-2*(k-1)*x*(1/y-y) := by
    field_simp
    ring
  exact sub_nonneg.mp (id ▸ mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hh)
end Weber
#print axioms Weber.endpoint_difficult

namespace Weber
theorem slope_transfer (x d k B : ℝ) (hx : 0 < x) (hxd : x ≤ d) (_hk : 1 ≤ k)
    (he : 2*(k-1)*(1-d^2) ≤ B) (hp : 0 ≤ B) :
    2*(k-1)*x*(1/d-d) ≤ B := by
  have hd := hx.trans_le hxd
  have hh : 2*(k-1)*x*(1/d-d) = 2*(k-1)*(1-d^2)*(x/d) := by
    field_simp
  rw [hh]
  exact (mul_le_mul_of_nonneg_right he (div_nonneg hx.le hd.le)).trans
    (mul_le_of_le_one_right hp ((div_le_one hd).mpr hxd))

theorem slope_large (x z y w k : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (hxz : x ≤ z) (hzy : z ≤ y) (hyw : y ≤ w)
    (hk : k = (x^2+z^2+y^2+w^2)/4) (hk1 : 1 ≤ k) :
    2*(k-1)*x*(1/y-y) ≤ 2*(k-y*w)+(y*w-x*z)*k/(x*z*(y*w)) := by
  have hz := hx.trans_le hxz
  have hy := hz.trans_le hzy
  have hw := hy.trans_le hyw
  have hp := mul_pos hx hz
  have hq := mul_pos hy hw
  have hpq := mul_le_mul (hxz.trans hzy) (hzy.trans hyw) hz.le hy.le
  have he := endpoint_large x z y w _ _ _ hk rfl rfl hpq hp
  by_cases h : 0 ≤ 2*(k-y*w)+(y*w-x*z)*k/(x*z*(y*w))
  · exact slope_transfer x y k _ hx (hxz.trans hzy) hk1 he h
  have h1 : 1 < y := by
    by_contra! h0
    exact h ((mul_nonneg (by linarith : 0 ≤ 2*(k-1)) (by nlinarith : 0 ≤ 1-y^2)).trans he)
  have hl : k < y*w := by
    have := div_nonneg (mul_nonneg (sub_nonneg.mpr hpq) (by linarith : 0 ≤ k))
      (mul_pos hp hq).le
    linarith
  exact endpoint_difficult x z y w k hx hx1 hxz h1 hyw hk hl
end Weber
#print axioms Weber.slope_large
namespace Weber
theorem endpoint_rows (x z y w k : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (hxz : x ≤ z) (hzy : z ≤ y) (hyw : y ≤ w)
    (hk : k = (x^2+z^2+y^2+w^2)/4) (hk1 : 1 ≤ k) :
    let U := 2*k-x*z-y*w+(y*w-x*z)*(k-1)
    let B := 2*(k-y*w)+(y*w-x*z)*k/(x*z*(y*w))
    let f := fun d : ℝ => 2*(k-1)*x*(1/d-d)
    f x ≤ U ∧ f z ≤ U ∧ f y ≤ B ∧ f w ≤ B := by
  intro U B f
  have hz := hx.trans_le hxz
  have hy := hz.trans_le hzy
  have hw := hy.trans_le hyw
  have hpq := mul_le_mul (hxz.trans hzy) (hzy.trans hyw) hz.le hy.le
  have hU : 0 ≤ U := by
    unfold U
    linarith only [hk,sq_nonneg (x-z),sq_nonneg (y-w),
      mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hk1)]
  have hl := slope_large x z y w k hx hx1 hxz hzy hyw hk hk1
  refine ⟨slope_transfer x x k U hx le_rfl hk1 ?_ hU,
    slope_transfer x z k U hx hxz hk1 ?_ hU, hl, ?_⟩
  · unfold U
    linarith only [endpoint_small x z y w k _ hk rfl (by linarith)]
  · unfold U
    have hk' : k = (z^2+x^2+y^2+w^2)/4 := by linarith
    linarith only [endpoint_small z x y w k _ hk' rfl (by linarith)]
  · apply le_trans _ hl
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) hx.le)
    exact sub_le_sub (one_div_le_one_div_of_le hy hyw) hyw

theorem endpoint_weighted (x z y w k a b c d : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (hxz : x ≤ z) (hzy : z ≤ y) (hyw : y ≤ w)
    (hk : k = (x^2+z^2+y^2+w^2)/4) (hk1 : 1 ≤ k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=1) (he : a*x^2+b*z^2+c*y^2+d*w^2=1) :
    let U := 2*k-x*z-y*w+(y*w-x*z)*(k-1)
    let B := 2*(k-y*w)+(y*w-x*z)*k/(x*z*(y*w))
    0 ≤ (a*x+b*z)*U+(c*y+d*w)*B := by
  intro U B
  obtain ⟨h1,h2,h3,h4⟩ := endpoint_rows x z y w k hx hx1 hxz hzy hyw hk hk1
  have hz := hx.trans_le hxz
  have hy := hz.trans_le hzy
  have hw := hy.trans_le hyw
  have aux (u v R : ℝ) (hu : 0 ≤ u) (hv : 0 < v)
      (hr : 2*(k-1)*x*(1/v-v) ≤ R) :
      2*(k-1)*x*(u-u*v^2) ≤ u*v*R := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hr (mul_nonneg hu hv.le))
    apply le_of_eq
    field_simp
  unfold U B
  linarith only [aux a x _ ha hx h1,aux b z _ hb hz h2,aux c y _ hc hy h3,
    aux d w _ hd hw h4,congrArg (fun t => 2*(k-1)*x*t) (hs.trans he.symm)]
end Weber
#print axioms Weber.endpoint_weighted
namespace Weber
theorem endpoint_unscale (p q k s : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hk : 0 < k) (hs : 0 < s) :
    let E := s^2
    let D := E^2*p*q
    let K := E*k
    let H := fun b => E^2+D*(1-2*E/K)-E*p*penalty E b
    H (E*p) = E^2*p/k*(2*k-p-q+(q-p)*(k-1)) ∧
    H (E*q) = E^2*p/k*(2*(k-q)+(q-p)*k/(p*q)) := by
  dsimp [penalty]
  constructor <;> field_simp <;> ring
end Weber
#print axioms Weber.endpoint_unscale
