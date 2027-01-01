module

public import WeberCoeffs

@[expose] public section

namespace Weber.Pack
set_option maxHeartbeats 4000000
theorem interpolate (x y z w h A p q lo hi r : ℝ)
    (hr : 0 ≤ r) (h0 : 0 ≤ simpleTarget x y z w h A p q 1 lo)
    (h1 : 0 ≤ simpleTarget x y z w h A p q 2 (lo+hi) -
      simpleTarget x y z w h A p q 1 lo - simpleTarget x y z w h A p q 1 hi)
    (h2 : 0 ≤ simpleTarget x y z w h A p q 1 hi) :
    0 ≤ simpleTarget x y z w h A p q (1+r) (lo+r*hi) := by
  have h := add_nonneg (add_nonneg h0 (mul_nonneg hr h1)) (mul_nonneg (sq_nonneg r) h2)
  apply h.trans
  apply le_of_eq
  unfold simpleTarget
  dsimp
  generalize x*y*(z+w)+z*w*(x+y) = Z
  generalize x*y+z*w+(x+y)*(z+w) = S
  generalize x+y+z+w = T
  generalize x*y = V
  generalize p*q = D
  generalize p+q = M
  generalize (p-q)^2 = I
  ring

theorem second_two (i j a t r : Real) (hi0 : 0 <= i) (hj0 : 0 <= j)
    (ha0 : 0 <= a) (ht0 : 0 <= t) (hr : 0 ≤ r)
    (hs : 0 <= -2*i^2*t-2*i*t+j^2+2*j*t+j-2*a*t+2*t^2)
    (ho : 0 <= 1+2*(a+i+i*i+j*(1+j+2*t))-(1+2*t)*(1+2*(j+t)))
    (hd : 0 <= j+t-i) (hk : 0 <= j+j^2-2*t^2) :
  let J := j+t
  let B := 1+2*t
  let x := B
  let y := x*(1+2*i)
  let z := x*(1+2*J)
  let w := 1+2*(a+i+i*i+j*(1+j+2*t))
  let h := 1+i+i^2+j^2+2*j*t+j+a+2*t^2+2*t
  let A := x*x*a
  let lo := A+x*x*(1+2*i*(1+i))
  let hi := B*(w+B*(B-1))-A
  0 ≤ simpleTarget x y z w h A (x*z) (y*w) (1+r) (lo+r*hi) ∧
  0 ≤ simpleTarget x y z w h A (y*z) (x*w) (1+r) (lo+r*hi) := by
  intro J B x y z w h A lo hi
  constructor
  · exact interpolate x y z w h A (x*z) (y*w) lo hi r hr
      (coeffXZBase i j a t hi0 hj0 ha0 ht0 hs ho hd hk)
      (coeffXZ1 i j a t hi0 hj0 ha0 ht0 hs ho hd hk)
      (coeffXZ2 i j a t hi0 hj0 ha0 ht0 hs ho hd hk)
  · exact interpolate x y z w h A (y*z) (x*w) lo hi r hr
      (coeffYZ0 i j a t hi0 hj0 ha0 ht0 hs ho hd hk)
      (coeffYZ1 i j a t hi0 hj0 ha0 ht0 hs ho hd hk)
      (coeffYZ2 i j a t hi0 hj0 ha0 ht0 hs ho hd hk)
end Weber.Pack
#print axioms Weber.Pack.second_two
