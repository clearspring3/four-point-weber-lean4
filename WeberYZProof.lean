module

public import WeberBridge

@[expose] public section

namespace Weber.Pack

def negativeYZ {R : Type} [CommRing R] (i j a t r : R) : R :=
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
  let p := y*z
  let q := x*w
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


def yzCheck (base : Int) : Bool :=
  accepts 127 436800 (negativeYZ base (base^21) (base^420) (base^4200) (base^109200))

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem yz_integer : yzCheck (2^128) = true := by decide +kernel
theorem yz_nonneg (i j a t r : Real) (hi0 : 0 <= i) (hj0 : 0 <= j)
    (ha0 : 0 <= a) (ht0 : 0 <= t) (hr0 : 0 <= r) :
    0 <= negativeYZ i j a t r := by
  let e := env 21 20 10 26 127 i j a t r
  have hi := var0 21 20 10 26 127 i j a t r
  have hj := var1 21 20 10 26 127 i j a t r
  have ha := var2 21 20 10 26 127 i j a t r
  have ht := var3 21 20 10 26 127 i j a t r
  have hr := var4 21 20 10 26 127 i j a t r
  have num1 : Cert e 1 1 1 0 := by simpa using Cert.num e 1
  have num2 : Cert e 2 2 2 0 := by simpa using Cert.num e 2
  have num3 : Cert e 3 3 3 0 := by simpa using Cert.num e 3
  have num4 : Cert e 4 4 4 0 := by simpa using Cert.num e 4
  have num6 : Cert e 6 6 6 0 := by simpa using Cert.num e 6
  have num8 : Cert e 8 8 8 0 := by simpa using Cert.num e 8
  have hJ := (Cert.add hi hj)
  have hd := (Cert.add (Cert.add (Cert.add hi (Cert.mul hi hi)) hJ) (Cert.mul hJ hJ))
  have hB := (Cert.add num1 ht)
  have hx := (Cert.mul num4 hB)
  have hy := (Cert.mul hx (Cert.add num1 (Cert.mul num2 hi)))
  have hz := (Cert.mul hx (Cert.add num1 (Cert.mul num2 hJ)))
  have hw := (Cert.add (Cert.add (Cert.add hx (Cert.mul (Cert.mul (Cert.mul num8 hB) hB) (Cert.add ha hd))) (Cert.mul num8 ht)) (Cert.mul (Cert.mul num6 ht) ht))
  have hh := (Cert.add (Cert.add (Cert.add (Cert.add num4 (Cert.mul num2 ht)) (Cert.mul (Cert.mul (Cert.mul num4 hB) hB) (Cert.add ha hd))) (Cert.mul num4 ht)) (Cert.mul (Cert.mul num3 ht) ht))
  have hA := (Cert.mul (Cert.mul hx hx) ha)
  have hlo := (Cert.add hA (Cert.mul (Cert.mul hx hx) (Cert.add num1 (Cert.mul (Cert.mul num2 hi) (Cert.add num1 hi)))))
  have hhi := (Cert.add (Cert.add hA (Cert.mul (Cert.mul hx hx) (Cert.add num1 (Cert.mul num2 hd)))) (Cert.mul (Cert.mul num8 ht) (Cert.add num2 ht)))
  have hp := (Cert.mul hy hz)
  have hq := (Cert.mul hx hw)
  have hb := (Cert.add num1 hr)
  have hF := (Cert.add hlo (Cert.mul hr hhi))
  have hE := (Cert.sub hF (Cert.mul hb hA))
  have hL := (Cert.sub (Cert.mul (Cert.mul hb hh) hh) hF)
  have hC := (Cert.mul hA hF)
  have hD := (Cert.mul hp hq)
  have hM := (Cert.add hp hq)
  have hT := (Cert.add (Cert.add (Cert.add hx hy) hz) hw)
  have hZ := (Cert.add (Cert.mul (Cert.mul hx hy) (Cert.add hz hw)) (Cert.mul (Cert.mul hz hw) (Cert.add hx hy)))
  have hS := (Cert.add (Cert.add (Cert.mul hx hy) (Cert.mul hz hw)) (Cert.mul (Cert.add hx hy) (Cert.add hz hw)))
  have hN := (Cert.add (Cert.mul (Cert.mul (Cert.mul (Cert.neg num4) (Cert.add hF (Cert.mul (Cert.mul num2 hA) hb))) hD) hL) (Cert.mul (Cert.mul hA hb) (Cert.add (Cert.mul (Cert.mul hh hh) (Cert.sub (Cert.mul (Cert.mul hT hZ) hb) (Cert.mul (Cert.mul num2 hF) hS))) (Cert.mul (Cert.mul num2 hh) (Cert.sub (Cert.mul (Cert.add hF (Cert.mul hb hA)) hZ) (Cert.mul (Cert.mul hb hT) hD))))))
  have hU := (Cert.sub (Cert.mul hb (Cert.add (Cert.add (Cert.mul hx hx) (Cert.mul hx hw)) (Cert.mul hw hw))) hE)
  have hV := (Cert.mul (Cert.mul hx hw) (Cert.add hE (Cert.mul (Cert.mul hb hx) hw)))
  have hresult := (Cert.add (Cert.mul (Cert.mul hN hV) (Cert.sq hM)) (Cert.mul (Cert.mul (Cert.mul num2 hh) hh) (Cert.add (Cert.add (Cert.mul (Cert.mul (Cert.mul (Cert.neg hb) (Cert.sub (Cert.mul hL hp) hC)) (Cert.cube hM)) hV) (Cert.mul (Cert.mul (Cert.mul (Cert.mul num4 (Cert.sub (Cert.mul hL (Cert.add hE (Cert.mul hb hp))) (Cert.mul (Cert.mul num2 hC) hb))) hD) hM) hV)) (Cert.mul (Cert.mul (Cert.mul hb hp) (Cert.sq (Cert.sub hp hq))) (Cert.sub (Cert.mul (Cert.mul hL hV) hM) (Cert.mul hC (Cert.add hV (Cert.mul hq hU))))))))

  exact Cert.finish (N := 436800) hresult hi0 hj0 ha0 ht0 hr0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) yz_integer
#print axioms yz_nonneg
end Weber.Pack
