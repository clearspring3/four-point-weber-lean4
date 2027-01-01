module

public import Mathlib.Tactic.FieldSimp
public import WeberFirst
public import WeberSecond
public import WeberSharp

@[expose] public section

namespace Weber.Pack
set_option maxHeartbeats 6000000

noncomputable def jnum (h A b u T Z S D : ℝ) : ℝ :=
  let L := b*h*h-u;
  -4*(u+2*A*b)*D*L+A*b*(h*h*(T*Z*b-2*u*S)+2*h*((u+b*A)*Z-b*T*D))

noncomputable def rawP (h p q b l e c N U V : ℝ) : ℝ :=
  let M := p+q
  let D := p*q
  N*V*M^2+2*h*h*(-b*(l*p-c)*M^3*V+4*(l*(e+b*p)-2*c*b)*D*M*V+
    b*p*(p-q)^2*(l*V*M-c*(V+q*U)))

theorem jnum_eq (h A b F T Z S D J : ℝ)
    (hj : 2*h^2*(h^2-F)*J = 4*D*((h^2-F-A)^2-h^2*(h^2-F))+
      A*((h*Z-2*D)*(h*T+2*A)+2*h*F*Z-2*h^2*F*S)) :
    jnum h A b (b*F) T Z S D = 2*h^2*(h^2-F)*J*b^2 := by
  rw [hj]
  unfold jnum
  ring

theorem rawP_eq (h p q b l e c N U V : ℝ) :
    rawP h p q b l e c N U V =
    N*V*(p+q)^2+2*h^2*(4*(l*e-b*c)*(p*q)*(p+q)*V+b*q*(p-q)^2*c*(V-p*U)) := by
  unfold rawP
  ring

theorem harmonic_scale (h p q b L E C J U V : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hv : 0 < V) :
    let G := 2*(p*q)/(p+q)
    rawP h p q b (b*L) (b*E) (b*L*C) (2*h^2*L*J*b^2) U V =
      (2*h^2*L*b^2*V*(p+q)^2)*(J+2*(E-C)*G+C*(p*q-G^2)*(1/p-U/V)) := by
  intro G
  rw [rawP_eq]
  unfold G
  field_simp
  ring

theorem harmonic_to_scalar (x y z w h A p q b F E L C J U V : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hv : 0 < V) (hh : 0 < h) (hl : 0 < L)
    (hb : 0 < b) (he : E = F-A) (hL : L = h^2-F) (hc : L*C = A*F)
    (hj : jnum h A b (b*F) (x+y+z+w) (x*y*(z+w)+z*w*(x+y)) (x*y+z*w+(x+y)*(z+w)) (p*q) =
      2*h^2*L*J*b^2)
    (H : 0 ≤ rawP h p q b (b*h*h-b*F) (b*F-b*A) (A*(b*F))
      (jnum h A b (b*F) (x+y+z+w) (x*y*(z+w)+z*w*(x+y)) (x*y+z*w+(x+y)*(z+w)) (p*q)) U V) :
    let G := 2*(p*q)/(p+q)
    0 ≤ J+2*(E-C)*G+C*(p*q-G^2)*(1/p-U/V) := by
  rw [hj,show b*h*h-b*F=b*L by rw [hL]; ring,
    show b*F-b*A=b*E by rw [he]; ring,show A*(b*F)=b*L*C by rw [mul_assoc,hc]; ring,
    harmonic_scale _ _ _ _ _ _ _ _ _ _ hp hq hv] at H
  exact nonneg_of_mul_nonneg_right H (by positivity)
end Weber.Pack
#print axioms Weber.Pack.harmonic_to_scalar
