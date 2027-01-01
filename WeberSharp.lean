module

public import WeberHorner

@[expose] public section

namespace Weber.Pack
set_option maxHeartbeats 5000000
noncomputable def sharpTarget (x y z w h A p q lo b F : ℝ) : ℝ :=
  let E := F-b*A
  let L := b*h*h-F
  let C := A*F
  let D := p*q
  let M := p+q
  let T := x+y+z+w
  let Z := x*y*(z+w)+z*w*(x+y)
  let S := x*y+z*w+(x+y)*(z+w)
  let N := -4*(F+2*A*b)*D*L+A*b*(h*h*(T*Z*b-2*F*S)+2*h*((F+b*A)*Z-b*T*D))
  let U := 2*w*w*b-F+b*lo
  let V := 2*x*y*w*w*b
  N*V*M^2+2*h*h*(-b*(L*p-C)*M^3*V+4*(L*(E+b*p)-2*C*b)*D*M*V+b*p*(p-q)^2*(L*V*M-C*(V+q*U)))

theorem sharp_interp (x y z w h A p q lo hi r : ℝ) :
    let P := sharpTarget x y z w h A p q lo
    2*P (1+r) (lo+r*hi) = (1+r)*(2*P 1 lo+r*(P 2 (lo+hi)-2*P 1 lo-2*P 1 hi)+r^2*(2*P 1 hi)) := by
  dsimp [sharpTarget]
  generalize x*y*(z+w)+z*w*(x+y) = Z
  generalize x*y+z*w+(x+y)*(z+w) = S
  generalize x+y+z+w = T
  generalize 2*x*y*w*w = V
  generalize 2*w*w = W
  generalize p*q = D
  generalize p+q = M
  generalize (p-q)^2 = I
  ring

theorem cut_interp (x y z h A lo hi r : ℝ) :
    let b := 1+r
    let F := lo+r*hi
    r*(b*h*h-F)*(F-b*A-b*x*x)-(x*x+A)*b*(b*(z*z-y*y)-2*r*(hi-lo)) =
    -(x*x+A)*(z*z-y*y) +
    r*((h*h-lo)*(lo-A-x*x)-(x*x+A)*(2*(z*z-y*y)-2*(hi-lo)))+
    r^2*((h*h-lo)*(hi-A-x*x)+(h*h-hi)*(lo-A-x*x)-(x*x+A)*(z*z-y*y-2*(hi-lo)))+
    r^3*((h*h-hi)*(hi-A-x*x)) := by
  dsimp
  ring

theorem mix_positive (d m r u v w a b c f : ℝ) (hd : 0 < d)
    (hm : 0 ≤ m) (hr : 0 ≤ r)
    (h0 : 0 ≤ d*u-a*m) (h1 : 0 ≤ d*(v+u)-b*m)
    (h2 : 0 ≤ d*(v+w)-c*m) (h3 : 0 ≤ d*w-f*m)
    (hg : 0 ≤ a+r*b+r^2*c+r^3*f) :
    0 ≤ (1+r)*(u+r*v+r^2*w) := by
  apply nonneg_of_mul_nonneg_right _ hd
  linarith only [h0,mul_nonneg hr h1,mul_nonneg (sq_nonneg r) h2,
    mul_nonneg (pow_nonneg hr 3) h3,mul_nonneg hg hm]
end Weber.Pack
#print axioms Weber.Pack.sharp_interp
