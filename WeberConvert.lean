module

public import WeberAlt

@[expose] public section

namespace Weber.Pack
noncomputable def harm (p q E C J V : ℝ) :=
  let G := 2*(p*q)/(p+q)
  J+2*(E-C)*G+C*(p*q-G^2)*(1/p-V)

theorem simple_to_scalar (x y z w h A p q b F E L C J : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) (hh : 0 < h) (hl : 0 < L)
    (hb : 0 < b) (he : E = F-A) (hL : L = h^2-F) (hc : L*C = A*F)
    (hj : numerator x y z w h A b (b*F) p q = 2*h^2*L*J*b^2)
    (H : 0 ≤ simpleTarget x y z w h A p q b (b*F)) :
    0 ≤ harm p q E C J (1/(x*y)) :=
  harmonic_to_scalar x y z w h A p q b F E L C J 1 (x*y) hp hq (by positivity) hh hl hb he hL hc hj H

theorem sharp_to_scalar (x y z w h A p q b F E L C J lo : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) (hw : 0 < w)
    (hh : 0 < h) (hl : 0 < L)
    (hb : 0 < b) (he : E = F-A) (hL : L = h^2-F) (hc : L*C = A*F)
    (hj : numerator x y z w h A b (b*F) p q = 2*h^2*L*J*b^2)
    (H : 0 ≤ sharpTarget x y z w h A p q lo b (b*F)) :
    0 ≤ harm p q E C J ((1-(F-lo)/(2*w^2))/(x*y)) := by
  rw [show (1-(F-lo)/(2*w^2))/(x*y) =
    (2*w*w*b-b*F+b*lo)/(2*x*y*w*w*b) by field_simp; ring]
  exact harmonic_to_scalar x y z w h A p q b F E L C J _ _ hp hq (by positivity)
    hh hl hb he hL hc hj H

theorem chord_to_scalar (x y z w h A p q b F E L C J lo hi r : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hw : 0 < w) (hh : 0 < h) (hl : 0 < L)
    (hb : 0 < b) (he : E = F-A) (hE : 0 < E) (hL : L = h^2-F) (hc : L*C = A*F)
    (hj : numerator x y z w h A b (b*F) p q = 2*h^2*L*J*b^2)
    (hr : 1+r=b) (hf : lo+r*hi=b*F)
    (H : 0 ≤ harmonicPoly x y z w h A lo hi p q r) :
    0 ≤ harm p q E C J ((x*x+x*w+w*w-E)/(x*w*(E+x*w))) := by
  change 0 ≤ rawP h p q (1+r) ((1+r)*h*h-(lo+r*hi)) (lo+r*hi-(1+r)*A)
    (A*(lo+r*hi)) (numerator x y z w h A (1+r) (lo+r*hi) p q)
    ((1+r)*(x*x+x*w+w*w)-(lo+r*hi-(1+r)*A)) (x*w*((lo+r*hi-(1+r)*A)+(1+r)*x*w)) at H
  rw [hr,hf] at H
  have hv : 0 < x*w*(b*F-b*A+b*x*w) := by rw [← mul_sub,← he]; positivity
  rw [show (x*x+x*w+w*w-E)/(x*w*(E+x*w)) =
    (b*(x*x+x*w+w*w)-(b*F-b*A))/(x*w*(b*F-b*A+b*x*w)) by
      rw [show b*F-b*A=b*E by rw [he]; ring,← mul_sub,
        show x*w*(b*E+b*x*w)=b*(x*w*(E+x*w)) by ring,mul_div_mul_left _ _ hb.ne']]
  exact harmonic_to_scalar x y z w h A p q b F E L C J _ _ hp hq hv hh hl hb he hL hc hj H

end Weber.Pack
#print axioms Weber.Pack.chord_to_scalar
#print axioms Weber.Pack.sharp_to_scalar
#print axioms Weber.Pack.simple_to_scalar
