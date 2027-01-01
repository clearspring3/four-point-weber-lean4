module

public import WeberBridge

@[expose] public section

namespace Weber.Pack

def negativeMix {R : Type} [CommRing R] (i j a t r : R) : R :=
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
  let harmonic := N*V*M^2+2*h*h*(-b*(L*p-C)*M^3*V+4*(L*(E+b*p)-2*C*b)*D*M*V+b*p*(p-q)^2*(L*V*M-C*(V+q*U)))
  let K := h*h-A
  let R1 := K*(b*b*D-E*E)
  let R0 := K*(b*p-E)^2+2*E*(b*D-K*E)
  let m := -4*(3*K*b-E)*D*L+b*K*(h*h*(T*Z*b-2*F*S)+2*h*((F+b*A)*Z-b*T*D))
  let alt := b*m*p*V*(b*b*D-E*E)+2*h*h*(b*L*p*V*((2*p-A)*b*R1-(E+F)*R0)+F*(b*(b*M-4*F)*R1*p*V-(b*b*D-F*F)*(R1*p*U+R0*V)))
  let gap := M*F-2*D*b
  let coef := 4294967296*((r^3*r^2)*(j^2)^2*((1+2*j)^3*(1+2*j)^2)^2+(a^3)^2*a)
  alt+coef*gap+64*(a^2+j^2)*b^3*B^3*harmonic


def mixCheck (base : Int) : Bool :=
  accepts 127 1403136 (negativeMix base (base^24) (base^576) (base^6912) (base^200448))


set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem mix_integer : mixCheck (2^128) = true := by decide +kernel
theorem mix_nonneg (i j a t r : Real) (hi0 : 0 <= i) (hj0 : 0 <= j)
    (ha0 : 0 <= a) (ht0 : 0 <= t) (hr0 : 0 <= r) :
    0 <= negativeMix i j a t r := by
  let e := env 24 24 12 29 127 i j a t r
  have hi := var0 24 24 12 29 127 i j a t r
  have hj := var1 24 24 12 29 127 i j a t r
  have ha := var2 24 24 12 29 127 i j a t r
  have ht := var3 24 24 12 29 127 i j a t r
  have hr := var4 24 24 12 29 127 i j a t r
  have num1 : Cert e 1 1 1 0 := by simpa using Cert.num e 1
  have num2 : Cert e 2 2 2 0 := by simpa using Cert.num e 2
  have num3 : Cert e 3 3 3 0 := by simpa using Cert.num e 3
  have num4 : Cert e 4 4 4 0 := by simpa using Cert.num e 4
  have num6 : Cert e 6 6 6 0 := by simpa using Cert.num e 6
  have num8 : Cert e 8 8 8 0 := by simpa using Cert.num e 8
  have num64 : Cert e 64 64 64 0 := by simpa using Cert.num e 64
  have num4294967296 : Cert e 4294967296 4294967296 4294967296 0 := by simpa using Cert.num e 4294967296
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
  have hharmonic := (Cert.add (Cert.mul (Cert.mul hN hV) (Cert.sq hM)) (Cert.mul (Cert.mul (Cert.mul num2 hh) hh) (Cert.add (Cert.add (Cert.mul (Cert.mul (Cert.mul (Cert.neg hb) (Cert.sub (Cert.mul hL hp) hC)) (Cert.cube hM)) hV) (Cert.mul (Cert.mul (Cert.mul (Cert.mul num4 (Cert.sub (Cert.mul hL (Cert.add hE (Cert.mul hb hp))) (Cert.mul (Cert.mul num2 hC) hb))) hD) hM) hV)) (Cert.mul (Cert.mul (Cert.mul hb hp) (Cert.sq (Cert.sub hp hq))) (Cert.sub (Cert.mul (Cert.mul hL hV) hM) (Cert.mul hC (Cert.add hV (Cert.mul hq hU))))))))
  have hK := (Cert.sub (Cert.mul hh hh) hA)
  have hR1 := (Cert.mul hK (Cert.sub (Cert.mul (Cert.mul hb hb) hD) (Cert.mul hE hE)))
  have hR0 := (Cert.add (Cert.mul hK (Cert.sq (Cert.sub (Cert.mul hb hp) hE))) (Cert.mul (Cert.mul num2 hE) (Cert.sub (Cert.mul hb hD) (Cert.mul hK hE))))
  have hm := (Cert.add (Cert.mul (Cert.mul (Cert.mul (Cert.neg num4) (Cert.sub (Cert.mul (Cert.mul num3 hK) hb) hE)) hD) hL) (Cert.mul (Cert.mul hb hK) (Cert.add (Cert.mul (Cert.mul hh hh) (Cert.sub (Cert.mul (Cert.mul hT hZ) hb) (Cert.mul (Cert.mul num2 hF) hS))) (Cert.mul (Cert.mul num2 hh) (Cert.sub (Cert.mul (Cert.add hF (Cert.mul hb hA)) hZ) (Cert.mul (Cert.mul hb hT) hD))))))
  have halt := (Cert.add (Cert.mul (Cert.mul (Cert.mul (Cert.mul hb hm) hp) hV) (Cert.sub (Cert.mul (Cert.mul hb hb) hD) (Cert.mul hE hE))) (Cert.mul (Cert.mul (Cert.mul num2 hh) hh) (Cert.add (Cert.mul (Cert.mul (Cert.mul (Cert.mul hb hL) hp) hV) (Cert.sub (Cert.mul (Cert.mul (Cert.sub (Cert.mul num2 hp) hA) hb) hR1) (Cert.mul (Cert.add hE hF) hR0))) (Cert.mul hF (Cert.sub (Cert.mul (Cert.mul (Cert.mul (Cert.mul hb (Cert.sub (Cert.mul hb hM) (Cert.mul num4 hF))) hR1) hp) hV) (Cert.mul (Cert.sub (Cert.mul (Cert.mul hb hb) hD) (Cert.mul hF hF)) (Cert.add (Cert.mul (Cert.mul hR1 hp) hU) (Cert.mul hR0 hV))))))))
  have hgap := (Cert.sub (Cert.mul hM hF) (Cert.mul (Cert.mul num2 hD) hb))
  have hcoef := (Cert.mul num4294967296 (Cert.add (Cert.mul (Cert.mul (Cert.mul (Cert.cube hr) (Cert.sq hr)) (Cert.sq (Cert.sq hj))) (Cert.sq (Cert.mul (Cert.cube (Cert.add num1 (Cert.mul num2 hj))) (Cert.sq (Cert.add num1 (Cert.mul num2 hj)))))) (Cert.mul (Cert.sq (Cert.cube ha)) ha)))
  have hresult := (Cert.add (Cert.add halt (Cert.mul hcoef hgap)) (Cert.mul (Cert.mul (Cert.mul (Cert.mul num64 (Cert.add (Cert.sq ha) (Cert.sq hj))) (Cert.cube hb)) (Cert.cube hB)) hharmonic))

  exact Cert.finish (N := 1403136) hresult hi0 hj0 ha0 ht0 hr0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) mix_integer
#print axioms mix_nonneg
end Weber.Pack
