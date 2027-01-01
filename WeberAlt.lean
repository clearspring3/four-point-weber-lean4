module

public import WeberScale
public import WeberProof

@[expose] public section

namespace Weber.Pack
set_option maxHeartbeats 4000000
noncomputable def rawAlt (h A b u T Z S p q U V : ℝ) : ℝ :=
  let E := u-b*A
  let L := b*h*h-u
  let D := p*q
  let M := p+q
  let K := h*h-A
  let R1 := K*(b*b*D-E*E)
  let R0 := K*(b*p-E)^2+2*E*(b*D-K*E)
  let m := -4*(3*K*b-E)*D*L+b*K*(h*h*(T*Z*b-2*u*S)+2*h*((u+b*A)*Z-b*T*D))
  b*m*p*V*(b*b*D-E*E)+2*h*h*(b*L*p*V*((2*p-A)*b*R1-(E+u)*R0)+u*(b*(b*M-4*u)*R1*p*V-(b*b*D-u*u)*(R1*p*U+R0*V)))

noncomputable def expandedAlt (h A b u e l K N p q U V : ℝ) : ℝ :=
  let D := p*q
  let c := A*u
  let R := b*b*D-e*e
  let W := b*b*D-u*u
  let raw := b*p*V*N+2*h*h*(2*p*V*(l*e-b*c)*u+p*W*(l*V-c*U)-(l*p-c)*(b*p-u)^2*V)
  let endpoint := K*(e*e+b*b*D-(b*p-e)^2)-2*b*D*e
  raw*K*R-2*h*h*V*(l*p-c)*W*endpoint

theorem alt_expand (h A b u T Z S p q U V : ℝ) :
    A*rawAlt h A b u T Z S p q U V =
    expandedAlt h A b u (u-b*A) (b*h*h-u) (h*h-A) (jnum h A b u T Z S (p*q)) p q U V := by
  unfold rawAlt expandedAlt jnum
  dsimp
  generalize h*h*(T*Z*b-2*u*S)+2*h*((u+b*A)*Z-b*T*(p*q)) = I
  ring

theorem alt_scale (h A b F E L C K J p q U V : ℝ)
    (hp : 0 < p) (hK : 0 < K) (hv : 0 < V) (hd : E^2 < p*q)
    (hc : L*C = A*F) :
    expandedAlt h A b (b*F) (b*E) (b*L) K (2*h^2*L*J*b^2) p q U V =
    (2*h^2*L*b^5*V*p*K*(p*q-E^2))*
    (J+2*(E-C)*F+(p*q-F^2)*(1-C*(U/V))-(p-C)*penalty F p-
      (1-C/p)*(p*q-F^2)/(p*q-E^2)*(E^2+p*q*(1-2*E/K)-p*penalty E p)) := by
  have hD := sub_pos.mpr hd
  unfold expandedAlt penalty
  dsimp
  rw [show A*(b*F)=b*(L*C) by rw [hc]; ring]
  field_simp
  ring
end Weber.Pack
#print axioms Weber.Pack.alt_expand
#print axioms Weber.Pack.alt_scale
namespace Weber.Pack
noncomputable def numerator (x y z w h A b u p q : ℝ) :=
  jnum h A b u (x+y+z+w) (x*y*(z+w)+z*w*(x+y)) (x*y+z*w+(x+y)*(z+w)) (p*q)

theorem alternative_to_scalar (x y z w h A p q lo hi r b F E L C K J : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hh : 0 < h) (hl : 0 < L) (ha : 0 < A)
    (hb : 0 < b) (he : E = F-A) (hL : L = h^2-F) (hc : L*C = A*F)
    (hk : K = h*h-A) (hK : 0 < K) (hE : 0 < E)
    (hr : 1+r=b) (hf : lo+r*hi=b*F)
    (hv : 0 < x*w*(b*E+b*x*w))
    (hj : numerator x y z w h A b (b*F) p q = 2*h^2*L*J*b^2)
    (hgap : (p+q)*(lo+r*hi)-2*(p*q)*(1+r) < 0)
    (hpoly : 0 ≤ comparisonPoly x y z w h A lo hi p q r) :
    let V := (x*x+x*w+w*w-E)/(x*w*(E+x*w))
    E^2 < p*q ∧ F^2 ≤ p*q ∧
    0 ≤ J+2*(E-C)*F+(p*q-F^2)*(1-C*V)-(p-C)*penalty F p-
      (1-C/p)*(p*q-F^2)/(p*q-E^2)*(E^2+p*q*(1-2*E/K)-p*penalty E p) := by
  intro V
  have hF : 0 < F := by linarith
  rw [hf,hr] at hgap
  have hf' : (p+q)*F < 2*(p*q) := by
    apply lt_of_mul_lt_mul_right _ hb.le
    linarith
  have hD : F^2 < p*q := by
    have h1 := mul_self_lt_mul_self (show 0 ≤ (p+q)*F by positivity) hf'
    have h2 := mul_nonneg (sq_nonneg (p-q)) (sq_nonneg F)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*p*q by positivity)
    nlinarith only [h1,h2]
  have hd : E^2 < p*q := lt_trans (by nlinarith : E^2 < F^2) hD
  refine ⟨hd,hD.le,?_⟩
  let U := b*(x*x+x*w+w*w)-b*E
  let D := x*w*(b*E+b*x*w)
  have hV : U/D=V := by
    unfold U D V
    rw [← mul_sub,show x*w*(b*E+b*x*w)=b*(x*w*(E+x*w)) by ring, mul_div_mul_left _ _ hb.ne']
  change 0 ≤ rawAlt h A (1+r) (lo+r*hi) (x+y+z+w) (x*y*(z+w)+z*w*(x+y))
    (x*y+z*w+(x+y)*(z+w)) p q
    ((1+r)*(x*x+x*w+w*w)-((lo+r*hi)-(1+r)*A)) (x*w*((lo+r*hi)-(1+r)*A+(1+r)*x*w)) at hpoly
  rw [hr,hf,show b*F-b*A=b*E by rw [he]; ring] at hpoly
  have H := mul_nonneg ha.le hpoly
  unfold numerator at hj
  rw [alt_expand, hj, ← hk,show b*F-b*A=b*E by rw [he]; ring,
    show b*h*h-b*F=b*L by rw [hL]; ring,
    alt_scale _ _ _ _ _ _ _ _ _ _ _ _ _ hp hK hv hd hc, hV] at H
  exact nonneg_of_mul_nonneg_right H (by have := sub_pos.mpr hd; positivity)
end Weber.Pack
#print axioms Weber.Pack.alternative_to_scalar
