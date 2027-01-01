module

public import WeberSlope
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace Weber

theorem endpoint_physical (x y z w K E a b c d : ℝ) (hx : 0 < x)
    (hxy : x ≤ y) (hyz : y ≤ z) (hzw : z ≤ w)
    (hk : K = (x^2+y^2+z^2+w^2)/4) (hek : E ≤ K) (hxE : x^2 ≤ E)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=1) (he : a*x^2+b*y^2+c*z^2+d*w^2=E) :
    let H := fun u => E^2+x*y*(z*w)*(1-2*E/K)-x*y*penalty E u
    0 ≤ (a*x+b*y)*H (x*y)+(c*z+d*w)*H (z*w) := by
  intro H
  have hy := hx.trans_le hxy
  have hz := hy.trans_le hyz
  have hw := hz.trans_le hzw
  have hE := lt_of_lt_of_le (pow_pos hx 2) hxE
  have hK := hE.trans_le hek
  let s := Real.sqrt E
  have hp : 0 < s := Real.sqrt_pos.mpr hE
  have hss : s^2 = E := Real.sq_sqrt hE.le
  have h0 := endpoint_weighted (x/s) (y/s) (z/s) (w/s) (K/s^2) a b c d
    (by positivity) ((div_le_one hp).mpr (by nlinarith))
    (div_le_div_of_nonneg_right hxy hp.le) (div_le_div_of_nonneg_right hyz hp.le)
    (div_le_div_of_nonneg_right hzw hp.le)
    (by rw [hk]; field_simp <;> ring) ((one_le_div (by positivity)).mpr (by rwa [hss]))
    ha hb hc hd hs (by field_simp; linarith)
  let p := x/s*(y/s)
  let q := z/s*(w/s)
  have hP : 0 < p := by unfold p; positivity
  have hQ : 0 < q := by unfold q; positivity
  have h1 := endpoint_unscale p q (K/s^2) s hP hQ (by positivity) hp
  have hp' : s^2*p = x*y := by unfold p; field_simp
  have hq' : s^2*q = z*w := by unfold q; field_simp
  have hD : (s^2)^2*p*q = x*y*(z*w) := by rw [← hp',← hq']; ring
  have hk' : s^2*(K/s^2) = K := by field_simp
  dsimp only at h1
  rw [hD,hk',hp',hq',hss] at h1
  unfold H
  rw [h1.1,h1.2,← hss]
  have hh := mul_nonneg (show 0 ≤ s*((s^2)^2*p/(K/s^2)) by positivity) h0
  unfold p q at *
  rw [show a*x+b*y=s*(a*(x/s)+b*(y/s)) by field_simp,
    show c*z+d*w=s*(c*(z/s)+d*(w/s)) by field_simp]
  convert hh using 1
  ring
end Weber
#print axioms Weber.endpoint_physical
