module

public import WeberBridge

@[expose] public section

namespace Weber.Pack

def negativeXY {R : Type} [CommRing R] (i j a t r : R) : R :=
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
  let p := x*y
  let q := z*w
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
  let multiplier := 89120571392*i^2*j^2*a + 68719476736*i^2*j*a + 2684354560*i^2*a + 208305913856*i*j^3*a + 722762465280*i*j^2*a*t + 87509958656*i*j^2*a + 166161547264*i*j*a*t + 4026531840*i*j*a*r + 14495514624*i*j*a + 805306368*i*a*t + 536870912*i*a + 79054241792*(j^2)^2*a*t + 34628173824*(j^2)^2*a + 247094837248*j^3*a*t + 5502926848*j^3*a*r + 17985175552*j^3*a + 315545878528*j^2*a*t^2 + 80396419072*j^2*a*t + 3221225472*j^2*a*r + 4563402752*j^2*a + 45701136384*j*a*t^2 + 2147483648*j*a*t*r + 10603200512*j*a*t + 536870912*j*a*r + 536870912*j*a
  let gap := M*F-2*D*b
  N*V*M^2+2*h*h*(-b*(L*p-C)*M^3*V+4*(L*(E+b*p)-2*C*b)*D*M*V+b*p*(p-q)^2*(L*V*M-C*(V+q*U)))-multiplier*gap


def xyCheck (base : Int) : Bool :=
  accepts 127 526240 (negativeXY base (base^23) (base^506) (base^5060) (base^131560))

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem xy_integer : xyCheck (2^128) = true := by decide +kernel
theorem xy_nonneg (i j a t r : Real) (hi0 : 0 <= i) (hj0 : 0 <= j)
    (ha0 : 0 <= a) (ht0 : 0 <= t) (hr0 : 0 <= r) :
    0 <= negativeXY i j a t r := by
  let e := env 23 22 10 26 127 i j a t r
  have hi := var0 23 22 10 26 127 i j a t r
  have hj := var1 23 22 10 26 127 i j a t r
  have ha := var2 23 22 10 26 127 i j a t r
  have ht := var3 23 22 10 26 127 i j a t r
  have hr := var4 23 22 10 26 127 i j a t r
  have num1 : Cert e 1 1 1 0 := by simpa using Cert.num e 1
  have num2 : Cert e 2 2 2 0 := by simpa using Cert.num e 2
  have num3 : Cert e 3 3 3 0 := by simpa using Cert.num e 3
  have num4 : Cert e 4 4 4 0 := by simpa using Cert.num e 4
  have num6 : Cert e 6 6 6 0 := by simpa using Cert.num e 6
  have num8 : Cert e 8 8 8 0 := by simpa using Cert.num e 8
  have num536870912 : Cert e 536870912 536870912 536870912 0 := by simpa using Cert.num e 536870912
  have num805306368 : Cert e 805306368 805306368 805306368 0 := by simpa using Cert.num e 805306368
  have num2147483648 : Cert e 2147483648 2147483648 2147483648 0 := by simpa using Cert.num e 2147483648
  have num2684354560 : Cert e 2684354560 2684354560 2684354560 0 := by simpa using Cert.num e 2684354560
  have num3221225472 : Cert e 3221225472 3221225472 3221225472 0 := by simpa using Cert.num e 3221225472
  have num4026531840 : Cert e 4026531840 4026531840 4026531840 0 := by simpa using Cert.num e 4026531840
  have num4563402752 : Cert e 4563402752 4563402752 4563402752 0 := by simpa using Cert.num e 4563402752
  have num5502926848 : Cert e 5502926848 5502926848 5502926848 0 := by simpa using Cert.num e 5502926848
  have num10603200512 : Cert e 10603200512 10603200512 10603200512 0 := by simpa using Cert.num e 10603200512
  have num14495514624 : Cert e 14495514624 14495514624 14495514624 0 := by simpa using Cert.num e 14495514624
  have num17985175552 : Cert e 17985175552 17985175552 17985175552 0 := by simpa using Cert.num e 17985175552
  have num34628173824 : Cert e 34628173824 34628173824 34628173824 0 := by simpa using Cert.num e 34628173824
  have num45701136384 : Cert e 45701136384 45701136384 45701136384 0 := by simpa using Cert.num e 45701136384
  have num68719476736 : Cert e 68719476736 68719476736 68719476736 0 := by simpa using Cert.num e 68719476736
  have num79054241792 : Cert e 79054241792 79054241792 79054241792 0 := by simpa using Cert.num e 79054241792
  have num80396419072 : Cert e 80396419072 80396419072 80396419072 0 := by simpa using Cert.num e 80396419072
  have num87509958656 : Cert e 87509958656 87509958656 87509958656 0 := by simpa using Cert.num e 87509958656
  have num89120571392 : Cert e 89120571392 89120571392 89120571392 0 := by simpa using Cert.num e 89120571392
  have num166161547264 : Cert e 166161547264 166161547264 166161547264 0 := by simpa using Cert.num e 166161547264
  have num208305913856 : Cert e 208305913856 208305913856 208305913856 0 := by simpa using Cert.num e 208305913856
  have num247094837248 : Cert e 247094837248 247094837248 247094837248 0 := by simpa using Cert.num e 247094837248
  have num315545878528 : Cert e 315545878528 315545878528 315545878528 0 := by simpa using Cert.num e 315545878528
  have num722762465280 : Cert e 722762465280 722762465280 722762465280 0 := by simpa using Cert.num e 722762465280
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
  have hp := (Cert.mul hx hy)
  have hq := (Cert.mul hz hw)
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
  have hmultiplier := (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.add (Cert.mul (Cert.mul (Cert.mul num89120571392 (Cert.sq hi)) (Cert.sq hj)) ha) (Cert.mul (Cert.mul (Cert.mul num68719476736 (Cert.sq hi)) hj) ha)) (Cert.mul (Cert.mul num2684354560 (Cert.sq hi)) ha)) (Cert.mul (Cert.mul (Cert.mul num208305913856 hi) (Cert.cube hj)) ha)) (Cert.mul (Cert.mul (Cert.mul (Cert.mul num722762465280 hi) (Cert.sq hj)) ha) ht)) (Cert.mul (Cert.mul (Cert.mul num87509958656 hi) (Cert.sq hj)) ha)) (Cert.mul (Cert.mul (Cert.mul (Cert.mul num166161547264 hi) hj) ha) ht)) (Cert.mul (Cert.mul (Cert.mul (Cert.mul num4026531840 hi) hj) ha) hr)) (Cert.mul (Cert.mul (Cert.mul num14495514624 hi) hj) ha)) (Cert.mul (Cert.mul (Cert.mul num805306368 hi) ha) ht)) (Cert.mul (Cert.mul num536870912 hi) ha)) (Cert.mul (Cert.mul (Cert.mul num79054241792 (Cert.sq (Cert.sq hj))) ha) ht)) (Cert.mul (Cert.mul num34628173824 (Cert.sq (Cert.sq hj))) ha)) (Cert.mul (Cert.mul (Cert.mul num247094837248 (Cert.cube hj)) ha) ht)) (Cert.mul (Cert.mul (Cert.mul num5502926848 (Cert.cube hj)) ha) hr)) (Cert.mul (Cert.mul num17985175552 (Cert.cube hj)) ha)) (Cert.mul (Cert.mul (Cert.mul num315545878528 (Cert.sq hj)) ha) (Cert.sq ht))) (Cert.mul (Cert.mul (Cert.mul num80396419072 (Cert.sq hj)) ha) ht)) (Cert.mul (Cert.mul (Cert.mul num3221225472 (Cert.sq hj)) ha) hr)) (Cert.mul (Cert.mul num4563402752 (Cert.sq hj)) ha)) (Cert.mul (Cert.mul (Cert.mul num45701136384 hj) ha) (Cert.sq ht))) (Cert.mul (Cert.mul (Cert.mul (Cert.mul num2147483648 hj) ha) ht) hr)) (Cert.mul (Cert.mul (Cert.mul num10603200512 hj) ha) ht)) (Cert.mul (Cert.mul (Cert.mul num536870912 hj) ha) hr)) (Cert.mul (Cert.mul num536870912 hj) ha))
  have hgap := (Cert.sub (Cert.mul hM hF) (Cert.mul (Cert.mul num2 hD) hb))
  have hresult := (Cert.sub (Cert.add (Cert.mul (Cert.mul hN hV) (Cert.sq hM)) (Cert.mul (Cert.mul (Cert.mul num2 hh) hh) (Cert.add (Cert.add (Cert.mul (Cert.mul (Cert.mul (Cert.neg hb) (Cert.sub (Cert.mul hL hp) hC)) (Cert.cube hM)) hV) (Cert.mul (Cert.mul (Cert.mul (Cert.mul num4 (Cert.sub (Cert.mul hL (Cert.add hE (Cert.mul hb hp))) (Cert.mul (Cert.mul num2 hC) hb))) hD) hM) hV)) (Cert.mul (Cert.mul (Cert.mul hb hp) (Cert.sq (Cert.sub hp hq))) (Cert.sub (Cert.mul (Cert.mul hL hV) hM) (Cert.mul hC (Cert.add hV (Cert.mul hq hU)))))))) (Cert.mul hmultiplier hgap))

  exact Cert.finish (N := 526240) hresult hi0 hj0 ha0 ht0 hr0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) xy_integer
#print axioms xy_nonneg
end Weber.Pack
