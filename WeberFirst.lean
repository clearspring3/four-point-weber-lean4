module

public import WeberMixProof
public import WeberXYProof
public import WeberXZProof
public import WeberYZProof

@[expose] public section

namespace Weber.Pack
noncomputable def harmonicPoly (x y z w h A lo hi p q r : Real) : Real :=
  let b := 1+r
  let F := lo+r*hi
  let E := F-b*A
  let L := b*h*h-F
  let C := A*F
  let D := p*q
  let M := p+q
  let T := x+y+z+w
  let Z := x*y*(z+w)+z*w*(x+y)
  let S := x*y+z*w+(x+y)*(z+w)
  let N := -4*(F+2*A*b)*D*L+A*b*(h*h*(T*Z*b-2*F*S)+2*h*((F+b*A)*Z-b*T*D))
  let U := b*(x*x+x*w+w*w)-E
  let V := x*w*(E+b*x*w)
  N*V*M^2+2*h*h*(-b*(L*p-C)*M^3*V+4*(L*(E+b*p)-2*C*b)*D*M*V+b*p*(p-q)^2*(L*V*M-C*(V+q*U)))

noncomputable def correction (i j a t r : Real) : Real :=
  89120571392*i^2*j^2*a + 68719476736*i^2*j*a + 2684354560*i^2*a + 208305913856*i*j^3*a + 722762465280*i*j^2*a*t + 87509958656*i*j^2*a + 166161547264*i*j*a*t + 4026531840*i*j*a*r + 14495514624*i*j*a + 805306368*i*a*t + 536870912*i*a + 79054241792*(j^2)^2*a*t + 34628173824*(j^2)^2*a + 247094837248*j^3*a*t + 5502926848*j^3*a*r + 17985175552*j^3*a + 315545878528*j^2*a*t^2 + 80396419072*j^2*a*t + 3221225472*j^2*a*r + 4563402752*j^2*a + 45701136384*j*a*t^2 + 2147483648*j*a*t*r + 10603200512*j*a*t + 536870912*j*a*r + 536870912*j*a

set_option maxHeartbeats 2000000
theorem first_region (i j a t r : Real) (hi0 : 0 <= i) (hj0 : 0 <= j)
    (ha0 : 0 <= a) (ht0 : 0 <= t) (hr0 : 0 <= r) :
  let J := i+j
  let d := i+i*i+J+J*J
  let B := 1+t
  let x := 4*B
  let y := x*(1+2*i)
  let z := x*(1+2*J)
  let w := x+8*B*B*(a+d)+8*t+6*t*t
  let h := 4+2*t+4*B*B*(a+d)+4*t+3*t*t
  let A := x*x*a
  let lo := A+x*x*(1+2*i*(1+i))
  let hi := A+x*x*(1+2*d)+8*t*(2+t)
  let Y := fun p q => harmonicPoly x y z w h A lo hi p q r
  0 <= Y (x*z) (y*w)  ∧  0 <= Y (y*z) (x*w)  ∧ 
    (0 <= (x*y+z*w)*(lo+r*hi)-2*(x*y*(z*w))*(1+r) -> 0 <= Y (x*y) (z*w)) := by
  intro J d B x y z w h A lo hi Y
  refine ⟨xz_nonneg i j a t r hi0 hj0 ha0 ht0 hr0,
    yz_nonneg i j a t r hi0 hj0 ha0 ht0 hr0, ?_⟩
  intro hg
  have hm : 0 <= correction i j a t r := by unfold correction; positivity
  have hb : 0 <= Y (x*y) (z*w) - correction i j a t r *
      ((x*y+z*w)*(lo+r*hi)-2*(x*y*(z*w))*(1+r)) :=
    xy_nonneg i j a t r hi0 hj0 ha0 ht0 hr0
  exact (mul_nonneg hm hg).trans (sub_nonneg.mp hb)

noncomputable def comparisonPoly (x y z w h A lo hi p q r : Real) : Real :=
  let b := 1+r
  let F := lo+r*hi
  let E := F-b*A
  let L := b*h*h-F
  let D := p*q
  let M := p+q
  let T := x+y+z+w
  let Z := x*y*(z+w)+z*w*(x+y)
  let S := x*y+z*w+(x+y)*(z+w)
  let U := b*(x*x+x*w+w*w)-E
  let V := x*w*(E+b*x*w)
  let K := h*h-A
  let R1 := K*(b*b*D-E*E)
  let R0 := K*(b*p-E)^2+2*E*(b*D-K*E)
  let m := -4*(3*K*b-E)*D*L+b*K*(h*h*(T*Z*b-2*F*S)+2*h*((F+b*A)*Z-b*T*D))
  let alt := b*m*p*V*(b*b*D-E*E)+2*h*h*(b*L*p*V*((2*p-A)*b*R1-(E+F)*R0)+F*(b*(b*M-4*F)*R1*p*V-(b*b*D-F*F)*(R1*p*U+R0*V)))
  alt

theorem first_full (i j a t r : Real) (hi0 : 0 <= i) (hj0 : 0 <= j)
    (ha0 : 0 <= a) (ht0 : 0 <= t) (hr0 : 0 <= r) :
  let J := i+j
  let d := i+i*i+J+J*J
  let B := 1+t
  let x := 4*B
  let y := x*(1+2*i)
  let z := x*(1+2*J)
  let w := x+8*B*B*(a+d)+8*t+6*t*t
  let h := 4+2*t+4*B*B*(a+d)+4*t+3*t*t
  let A := x*x*a
  let lo := A+x*x*(1+2*i*(1+i))
  let hi := A+x*x*(1+2*d)+8*t*(2+t)
  let Y := fun p q => harmonicPoly x y z w h A lo hi p q r
  0 <= Y (x*z) (y*w)  ∧  0 <= Y (y*z) (x*w)  ∧ 

    (0 <= Y (x*y) (z*w) ∨
      ((x*y+z*w)*(lo+r*hi)-2*(x*y*(z*w))*(1+r) < 0 ∧
       0 <= comparisonPoly x y z w h A lo hi (x*y) (z*w) r)) := by
  intro J d B x y z w h A lo hi Y
  obtain ⟨hp,hq,hg⟩ := first_region i j a t r hi0 hj0 ha0 ht0 hr0
  refine ⟨hp,hq,?_⟩
  rcases le_or_gt 0 (Y (x*y) (z*w)) with h0|h0
  · exact Or.inl h0
  have hgap : (x*y+z*w)*(lo+r*hi)-2*(x*y*(z*w))*(1+r) < 0 :=
    lt_of_not_ge (fun he => (not_lt.mpr (hg he)) h0)
  refine Or.inr ⟨hgap,?_⟩
  let coef : Real := 4294967296*((r^3*r^2)*(j^2)^2*((1+2*j)^3*(1+2*j)^2)^2+(a^3)^2*a)
  have h1 := mul_nonpos_of_nonneg_of_nonpos (show 0 <= coef by unfold coef; positivity) hgap.le
  have h2 := mul_nonpos_of_nonneg_of_nonpos
    (show 0 <= 64*(a^2+j^2)*(1+r)^3*B^3 by unfold B; positivity) h0.le
  have hc : 0 <= comparisonPoly x y z w h A lo hi (x*y) (z*w) r +
      coef*((x*y+z*w)*(lo+r*hi)-2*(x*y*(z*w))*(1+r))+
      64*(a^2+j^2)*(1+r)^3*B^3*Y (x*y) (z*w) :=
    mix_nonneg i j a t r hi0 hj0 ha0 ht0 hr0
  exact (hc.trans (add_le_of_nonpos_right h2)).trans (add_le_of_nonpos_right h1)
end Weber.Pack
#print axioms Weber.Pack.first_full
