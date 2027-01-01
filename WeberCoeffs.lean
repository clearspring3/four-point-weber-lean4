module

public import WeberXZBase
public import WeberXZ1
public import WeberXZ2
public import WeberYZ0
public import WeberYZ1
public import WeberYZ2

@[expose] public section

namespace Weber.Pack
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable def simpleTarget (x y z w h A p q b F : Real) : Real :=
  let E := F-b*A
  let L := b*h*h-F
  let C := A*F
  let D := p*q
  let M := p+q
  let T := x+y+z+w
  let Z := x*y*(z+w)+z*w*(x+y)
  let S := x*y+z*w+(x+y)*(z+w)
  let N := -4*(F+2*A*b)*D*L+A*b*(h*h*(T*Z*b-2*F*S)+2*h*((F+b*A)*Z-b*T*D))
  let U := 1
  let V := x*y
  N*V*M^2+2*h*h*(-b*(L*p-C)*M^3*V+4*(L*(E+b*p)-2*C*b)*D*M*V+b*p*(p-q)^2*(L*V*M-C*(V+q*U)))

theorem coeffXZBase (i j a t : Real) (hi0 : 0 <= i) (hj0 : 0 <= j)
    (ha0 : 0 <= a) (ht0 : 0 <= t)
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
  let p := x*z
  let q := y*w
  0 <= simpleTarget x y z w h A p q 1 lo := by
  intro J B x y z w h A lo hi p q
  let gen0 : Real := -2*i^2*t-2*i*t+j^2+2*j*t+j-2*a*t+2*t^2
  have hgen0 : 0 <= gen0 := hs
  let gen1 : Real := w-z
  have hgen1 : 0 <= gen1 := ho
  let gen2 : Real := j+t-i
  have hgen2 : 0 <= gen2 := hd
  let gen3 : Real := j+j^2-2*t^2
  have hgen3 : 0 <= gen3 := hk
  let gen4 : Real := gen0^2
  have hgen4 : 0 <= gen4 := by unfold gen4; positivity
  let gen5 : Real := gen0^3
  have hgen5 : 0 <= gen5 := by unfold gen5; positivity
  let gen7 : Real := gen0*gen1
  have hgen7 : 0 <= gen7 := by unfold gen7; positivity
  let gen8 : Real := gen0*gen2
  have hgen8 : 0 <= gen8 := by unfold gen8; positivity
  let gen9 : Real := gen0*gen3
  have hgen9 : 0 <= gen9 := by unfold gen9; positivity
  let gen10 : Real := gen1*gen1
  have hgen10 : 0 <= gen10 := by unfold gen10; positivity
  let gen11 : Real := gen1*gen2
  have hgen11 : 0 <= gen11 := by unfold gen11; positivity
  let gen12 : Real := gen1*gen3
  have hgen12 : 0 <= gen12 := by unfold gen12; positivity
  let gen14 : Real := gen2*gen3
  have hgen14 : 0 <= gen14 := by unfold gen14; positivity
  let gen17 : Real := (i-j)^2
  have hgen17 : 0 <= gen17 := by unfold gen17; positivity
  let gen18 : Real := (j-t)^2
  have hgen18 : 0 <= gen18 := by unfold gen18; positivity
  let gen19 : Real := (a-t)^2
  have hgen19 : 0 <= gen19 := by unfold gen19; positivity
  let gen20 : Real := (i-2*t)^2
  have hgen20 : 0 <= gen20 := by unfold gen20; positivity
  let gen21 : Real := (a-2*t)^2
  have hgen21 : 0 <= gen21 := by unfold gen21; positivity
  have posmulXZBase0 := HP.pos mulXZBase0 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZBase1 := HP.pos mulXZBase1 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZBase2 := HP.pos mulXZBase2 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZBase3 := HP.pos mulXZBase3 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZBase4 := HP.pos mulXZBase4 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZBase5 := HP.pos mulXZBase5 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZBase7 := HP.pos mulXZBase7 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZBase8 := HP.pos mulXZBase8 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZBase9 := HP.pos mulXZBase9 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZBase10 := HP.pos mulXZBase10 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZBase11 := HP.pos mulXZBase11 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZBase12 := HP.pos mulXZBase12 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZBase14 := HP.pos mulXZBase14 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZBase17 := HP.pos mulXZBase17 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZBase18 := HP.pos mulXZBase18 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZBase19 := HP.pos mulXZBase19 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZBase20 := HP.pos mulXZBase20 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZBase21 := HP.pos mulXZBase21 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  let W : Real := (((((HP.eval i j a t 0 mulXZBase0)*gen0+(HP.eval i j a t 0 mulXZBase1)*gen1)+((HP.eval i j a t 0 mulXZBase2)*gen2+(HP.eval i j a t 0 mulXZBase3)*gen3))+(((HP.eval i j a t 0 mulXZBase4)*gen4+(HP.eval i j a t 0 mulXZBase5)*gen5)+((HP.eval i j a t 0 mulXZBase7)*gen7+((HP.eval i j a t 0 mulXZBase8)*gen8+(HP.eval i j a t 0 mulXZBase9)*gen9))))+((((HP.eval i j a t 0 mulXZBase10)*gen10+(HP.eval i j a t 0 mulXZBase11)*gen11)+((HP.eval i j a t 0 mulXZBase12)*gen12+(HP.eval i j a t 0 mulXZBase14)*gen14))+(((HP.eval i j a t 0 mulXZBase17)*gen17+(HP.eval i j a t 0 mulXZBase18)*gen18)+((HP.eval i j a t 0 mulXZBase19)*gen19+((HP.eval i j a t 0 mulXZBase20)*gen20+(HP.eval i j a t 0 mulXZBase21)*gen21)))))
  have hW : 0 <= W := by unfold W; positivity
  have hB : 0 < B := by unfold B; positivity
  have hg : 0 <= 3618335412551798640587171566383612150892364116689598884000*(simpleTarget x y z w h A p q 1 lo)*(1+i+j+t+a)-(1+2*i)*(B^3)^2*B*W :=
    residualXZBase i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have hh := (show 0 <= (1+2*i)*(B^3)^2*B*W by positivity).trans (sub_nonneg.mp hg)
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hh (by positivity)) (by positivity)
#print axioms coeffXZBase

theorem coeffXZ1 (i j a t : Real) (hi0 : 0 <= i) (hj0 : 0 <= j)
    (ha0 : 0 <= a) (ht0 : 0 <= t)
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
  let p := x*z
  let q := y*w
  0 <= simpleTarget x y z w h A p q 2 (lo+hi)-simpleTarget x y z w h A p q 1 lo-simpleTarget x y z w h A p q 1 hi := by
  intro J B x y z w h A lo hi p q
  let gen0 : Real := -2*i^2*t-2*i*t+j^2+2*j*t+j-2*a*t+2*t^2
  have hgen0 : 0 <= gen0 := hs
  let gen1 : Real := w-z
  have hgen1 : 0 <= gen1 := ho
  let gen2 : Real := j+t-i
  have hgen2 : 0 <= gen2 := hd
  let gen3 : Real := j+j^2-2*t^2
  have hgen3 : 0 <= gen3 := hk
  let gen4 : Real := gen0^2
  have hgen4 : 0 <= gen4 := by unfold gen4; positivity
  let gen5 : Real := gen0^3
  have hgen5 : 0 <= gen5 := by unfold gen5; positivity
  let gen7 : Real := gen0*gen1
  have hgen7 : 0 <= gen7 := by unfold gen7; positivity
  let gen8 : Real := gen0*gen2
  have hgen8 : 0 <= gen8 := by unfold gen8; positivity
  let gen10 : Real := gen1*gen1
  have hgen10 : 0 <= gen10 := by unfold gen10; positivity
  let gen11 : Real := gen1*gen2
  have hgen11 : 0 <= gen11 := by unfold gen11; positivity
  let gen12 : Real := gen1*gen3
  have hgen12 : 0 <= gen12 := by unfold gen12; positivity
  let gen13 : Real := gen2*gen2
  have hgen13 : 0 <= gen13 := by unfold gen13; positivity
  let gen14 : Real := gen2*gen3
  have hgen14 : 0 <= gen14 := by unfold gen14; positivity
  let gen15 : Real := gen3*gen3
  have hgen15 : 0 <= gen15 := by unfold gen15; positivity
  let gen18 : Real := (j-t)^2
  have hgen18 : 0 <= gen18 := by unfold gen18; positivity
  let gen19 : Real := (a-t)^2
  have hgen19 : 0 <= gen19 := by unfold gen19; positivity
  let gen21 : Real := (a-2*t)^2
  have hgen21 : 0 <= gen21 := by unfold gen21; positivity
  have posmulXZ10 := HP.pos mulXZ10 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ11 := HP.pos mulXZ11 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ12 := HP.pos mulXZ12 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ13 := HP.pos mulXZ13 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ14 := HP.pos mulXZ14 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ15 := HP.pos mulXZ15 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ17 := HP.pos mulXZ17 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ18 := HP.pos mulXZ18 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ110 := HP.pos mulXZ110 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ111 := HP.pos mulXZ111 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ112 := HP.pos mulXZ112 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ113 := HP.pos mulXZ113 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ114 := HP.pos mulXZ114 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ115 := HP.pos mulXZ115 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ118 := HP.pos mulXZ118 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ119 := HP.pos mulXZ119 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ121 := HP.pos mulXZ121 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  let W : Real := (((((HP.eval i j a t 0 mulXZ10)*gen0+(HP.eval i j a t 0 mulXZ11)*gen1)+((HP.eval i j a t 0 mulXZ12)*gen2+(HP.eval i j a t 0 mulXZ13)*gen3))+(((HP.eval i j a t 0 mulXZ14)*gen4+(HP.eval i j a t 0 mulXZ15)*gen5)+((HP.eval i j a t 0 mulXZ17)*gen7+(HP.eval i j a t 0 mulXZ18)*gen8)))+((((HP.eval i j a t 0 mulXZ110)*gen10+(HP.eval i j a t 0 mulXZ111)*gen11)+((HP.eval i j a t 0 mulXZ112)*gen12+(HP.eval i j a t 0 mulXZ113)*gen13))+(((HP.eval i j a t 0 mulXZ114)*gen14+(HP.eval i j a t 0 mulXZ115)*gen15)+((HP.eval i j a t 0 mulXZ118)*gen18+((HP.eval i j a t 0 mulXZ119)*gen19+(HP.eval i j a t 0 mulXZ121)*gen21)))))
  have hW : 0 <= W := by unfold W; positivity
  have hB : 0 < B := by unfold B; positivity
  have hg : 0 <= 14339835444060*(simpleTarget x y z w h A p q 2 (lo+hi)-simpleTarget x y z w h A p q 1 lo-simpleTarget x y z w h A p q 1 hi)*(1+i+j+t+a)-(1+2*i)*(B^3)^2*B*W :=
    residualXZ1 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have hh := (show 0 <= (1+2*i)*(B^3)^2*B*W by positivity).trans (sub_nonneg.mp hg)
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hh (by positivity)) (by positivity)
#print axioms coeffXZ1

theorem coeffXZ2 (i j a t : Real) (hi0 : 0 <= i) (hj0 : 0 <= j)
    (ha0 : 0 <= a) (ht0 : 0 <= t)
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
  let p := x*z
  let q := y*w
  0 <= simpleTarget x y z w h A p q 1 hi := by
  intro J B x y z w h A lo hi p q
  let gen0 : Real := -2*i^2*t-2*i*t+j^2+2*j*t+j-2*a*t+2*t^2
  have hgen0 : 0 <= gen0 := hs
  let gen1 : Real := w-z
  have hgen1 : 0 <= gen1 := ho
  let gen2 : Real := j+t-i
  have hgen2 : 0 <= gen2 := hd
  let gen3 : Real := j+j^2-2*t^2
  have hgen3 : 0 <= gen3 := hk
  let gen4 : Real := gen0^2
  have hgen4 : 0 <= gen4 := by unfold gen4; positivity
  let gen5 : Real := gen0^3
  have hgen5 : 0 <= gen5 := by unfold gen5; positivity
  let gen7 : Real := gen0*gen1
  have hgen7 : 0 <= gen7 := by unfold gen7; positivity
  let gen8 : Real := gen0*gen2
  have hgen8 : 0 <= gen8 := by unfold gen8; positivity
  let gen9 : Real := gen0*gen3
  have hgen9 : 0 <= gen9 := by unfold gen9; positivity
  let gen10 : Real := gen1*gen1
  have hgen10 : 0 <= gen10 := by unfold gen10; positivity
  let gen11 : Real := gen1*gen2
  have hgen11 : 0 <= gen11 := by unfold gen11; positivity
  let gen12 : Real := gen1*gen3
  have hgen12 : 0 <= gen12 := by unfold gen12; positivity
  let gen13 : Real := gen2*gen2
  have hgen13 : 0 <= gen13 := by unfold gen13; positivity
  let gen14 : Real := gen2*gen3
  have hgen14 : 0 <= gen14 := by unfold gen14; positivity
  let gen15 : Real := gen3*gen3
  have hgen15 : 0 <= gen15 := by unfold gen15; positivity
  let gen21 : Real := (a-2*t)^2
  have hgen21 : 0 <= gen21 := by unfold gen21; positivity
  have posmulXZ20 := HP.pos mulXZ20 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ21 := HP.pos mulXZ21 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ22 := HP.pos mulXZ22 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ23 := HP.pos mulXZ23 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ24 := HP.pos mulXZ24 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ25 := HP.pos mulXZ25 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ27 := HP.pos mulXZ27 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ28 := HP.pos mulXZ28 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ29 := HP.pos mulXZ29 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ210 := HP.pos mulXZ210 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ211 := HP.pos mulXZ211 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ212 := HP.pos mulXZ212 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ213 := HP.pos mulXZ213 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ214 := HP.pos mulXZ214 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ215 := HP.pos mulXZ215 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulXZ221 := HP.pos mulXZ221 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  let W : Real := (((((HP.eval i j a t 0 mulXZ20)*gen0+(HP.eval i j a t 0 mulXZ21)*gen1)+((HP.eval i j a t 0 mulXZ22)*gen2+(HP.eval i j a t 0 mulXZ23)*gen3))+(((HP.eval i j a t 0 mulXZ24)*gen4+(HP.eval i j a t 0 mulXZ25)*gen5)+((HP.eval i j a t 0 mulXZ27)*gen7+(HP.eval i j a t 0 mulXZ28)*gen8)))+((((HP.eval i j a t 0 mulXZ29)*gen9+(HP.eval i j a t 0 mulXZ210)*gen10)+((HP.eval i j a t 0 mulXZ211)*gen11+(HP.eval i j a t 0 mulXZ212)*gen12))+(((HP.eval i j a t 0 mulXZ213)*gen13+(HP.eval i j a t 0 mulXZ214)*gen14)+((HP.eval i j a t 0 mulXZ215)*gen15+(HP.eval i j a t 0 mulXZ221)*gen21))))
  have hW : 0 <= W := by unfold W; positivity
  have hB : 0 < B := by unfold B; positivity
  have hg : 0 <= 3081921552171000*(simpleTarget x y z w h A p q 1 hi)*(1+i+j+t+a)-(1+2*i)*(B^3)^2*B*W :=
    residualXZ2 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have hh := (show 0 <= (1+2*i)*(B^3)^2*B*W by positivity).trans (sub_nonneg.mp hg)
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hh (by positivity)) (by positivity)
#print axioms coeffXZ2

theorem coeffYZ0 (i j a t : Real) (hi0 : 0 <= i) (hj0 : 0 <= j)
    (ha0 : 0 <= a) (ht0 : 0 <= t)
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
  let p := y*z
  let q := x*w
  0 <= simpleTarget x y z w h A p q 1 lo := by
  intro J B x y z w h A lo hi p q
  let gen0 : Real := -2*i^2*t-2*i*t+j^2+2*j*t+j-2*a*t+2*t^2
  have hgen0 : 0 <= gen0 := hs
  let gen1 : Real := w-z
  have hgen1 : 0 <= gen1 := ho
  let gen2 : Real := j+t-i
  have hgen2 : 0 <= gen2 := hd
  let gen3 : Real := j+j^2-2*t^2
  have hgen3 : 0 <= gen3 := hk
  let gen4 : Real := gen0^2
  have hgen4 : 0 <= gen4 := by unfold gen4; positivity
  let gen5 : Real := gen0^3
  have hgen5 : 0 <= gen5 := by unfold gen5; positivity
  let gen7 : Real := gen0*gen1
  have hgen7 : 0 <= gen7 := by unfold gen7; positivity
  let gen8 : Real := gen0*gen2
  have hgen8 : 0 <= gen8 := by unfold gen8; positivity
  let gen9 : Real := gen0*gen3
  have hgen9 : 0 <= gen9 := by unfold gen9; positivity
  let gen10 : Real := gen1*gen1
  have hgen10 : 0 <= gen10 := by unfold gen10; positivity
  let gen11 : Real := gen1*gen2
  have hgen11 : 0 <= gen11 := by unfold gen11; positivity
  let gen12 : Real := gen1*gen3
  have hgen12 : 0 <= gen12 := by unfold gen12; positivity
  let gen13 : Real := gen2*gen2
  have hgen13 : 0 <= gen13 := by unfold gen13; positivity
  let gen14 : Real := gen2*gen3
  have hgen14 : 0 <= gen14 := by unfold gen14; positivity
  let gen15 : Real := gen3*gen3
  have hgen15 : 0 <= gen15 := by unfold gen15; positivity
  let gen17 : Real := (i-j)^2
  have hgen17 : 0 <= gen17 := by unfold gen17; positivity
  let gen18 : Real := (j-t)^2
  have hgen18 : 0 <= gen18 := by unfold gen18; positivity
  let gen19 : Real := (a-t)^2
  have hgen19 : 0 <= gen19 := by unfold gen19; positivity
  let gen20 : Real := (i-2*t)^2
  have hgen20 : 0 <= gen20 := by unfold gen20; positivity
  have posmulYZ00 := HP.pos mulYZ00 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ01 := HP.pos mulYZ01 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ02 := HP.pos mulYZ02 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ03 := HP.pos mulYZ03 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ04 := HP.pos mulYZ04 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ05 := HP.pos mulYZ05 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ07 := HP.pos mulYZ07 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ08 := HP.pos mulYZ08 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ09 := HP.pos mulYZ09 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ010 := HP.pos mulYZ010 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ011 := HP.pos mulYZ011 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ012 := HP.pos mulYZ012 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ013 := HP.pos mulYZ013 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ014 := HP.pos mulYZ014 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ015 := HP.pos mulYZ015 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ017 := HP.pos mulYZ017 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ018 := HP.pos mulYZ018 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ019 := HP.pos mulYZ019 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ020 := HP.pos mulYZ020 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  let W : Real := (((((HP.eval i j a t 0 mulYZ00)*gen0+(HP.eval i j a t 0 mulYZ01)*gen1)+((HP.eval i j a t 0 mulYZ02)*gen2+(HP.eval i j a t 0 mulYZ03)*gen3))+(((HP.eval i j a t 0 mulYZ04)*gen4+(HP.eval i j a t 0 mulYZ05)*gen5)+((HP.eval i j a t 0 mulYZ07)*gen7+((HP.eval i j a t 0 mulYZ08)*gen8+(HP.eval i j a t 0 mulYZ09)*gen9))))+((((HP.eval i j a t 0 mulYZ010)*gen10+(HP.eval i j a t 0 mulYZ011)*gen11)+((HP.eval i j a t 0 mulYZ012)*gen12+((HP.eval i j a t 0 mulYZ013)*gen13+(HP.eval i j a t 0 mulYZ014)*gen14)))+(((HP.eval i j a t 0 mulYZ015)*gen15+(HP.eval i j a t 0 mulYZ017)*gen17)+((HP.eval i j a t 0 mulYZ018)*gen18+((HP.eval i j a t 0 mulYZ019)*gen19+(HP.eval i j a t 0 mulYZ020)*gen20)))))
  have hW : 0 <= W := by unfold W; positivity
  have hB : 0 < B := by unfold B; positivity
  have hg : 0 <= 1337547801268932807445083127299119261800190647837900302434601097192645071918169204345307122884338348371365467068721990460*(simpleTarget x y z w h A p q 1 lo)*(1+i+j+t+a)-(1+2*i)*(B^3)^2*B*W :=
    residualYZ0 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have hh := (show 0 <= (1+2*i)*(B^3)^2*B*W by positivity).trans (sub_nonneg.mp hg)
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hh (by positivity)) (by positivity)
#print axioms coeffYZ0

theorem coeffYZ1 (i j a t : Real) (hi0 : 0 <= i) (hj0 : 0 <= j)
    (ha0 : 0 <= a) (ht0 : 0 <= t)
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
  let p := y*z
  let q := x*w
  0 <= simpleTarget x y z w h A p q 2 (lo+hi)-simpleTarget x y z w h A p q 1 lo-simpleTarget x y z w h A p q 1 hi := by
  intro J B x y z w h A lo hi p q
  let gen0 : Real := -2*i^2*t-2*i*t+j^2+2*j*t+j-2*a*t+2*t^2
  have hgen0 : 0 <= gen0 := hs
  let gen1 : Real := w-z
  have hgen1 : 0 <= gen1 := ho
  let gen2 : Real := j+t-i
  have hgen2 : 0 <= gen2 := hd
  let gen3 : Real := j+j^2-2*t^2
  have hgen3 : 0 <= gen3 := hk
  let gen4 : Real := gen0^2
  have hgen4 : 0 <= gen4 := by unfold gen4; positivity
  let gen5 : Real := gen0^3
  have hgen5 : 0 <= gen5 := by unfold gen5; positivity
  let gen7 : Real := gen0*gen1
  have hgen7 : 0 <= gen7 := by unfold gen7; positivity
  let gen8 : Real := gen0*gen2
  have hgen8 : 0 <= gen8 := by unfold gen8; positivity
  let gen9 : Real := gen0*gen3
  have hgen9 : 0 <= gen9 := by unfold gen9; positivity
  let gen10 : Real := gen1*gen1
  have hgen10 : 0 <= gen10 := by unfold gen10; positivity
  let gen11 : Real := gen1*gen2
  have hgen11 : 0 <= gen11 := by unfold gen11; positivity
  let gen12 : Real := gen1*gen3
  have hgen12 : 0 <= gen12 := by unfold gen12; positivity
  let gen14 : Real := gen2*gen3
  have hgen14 : 0 <= gen14 := by unfold gen14; positivity
  let gen15 : Real := gen3*gen3
  have hgen15 : 0 <= gen15 := by unfold gen15; positivity
  let gen17 : Real := (i-j)^2
  have hgen17 : 0 <= gen17 := by unfold gen17; positivity
  let gen19 : Real := (a-t)^2
  have hgen19 : 0 <= gen19 := by unfold gen19; positivity
  have posmulYZ10 := HP.pos mulYZ10 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ11 := HP.pos mulYZ11 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ12 := HP.pos mulYZ12 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ13 := HP.pos mulYZ13 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ14 := HP.pos mulYZ14 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ15 := HP.pos mulYZ15 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ17 := HP.pos mulYZ17 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ18 := HP.pos mulYZ18 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ19 := HP.pos mulYZ19 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ110 := HP.pos mulYZ110 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ111 := HP.pos mulYZ111 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ112 := HP.pos mulYZ112 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ114 := HP.pos mulYZ114 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ115 := HP.pos mulYZ115 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ117 := HP.pos mulYZ117 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ119 := HP.pos mulYZ119 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  let W : Real := (((((HP.eval i j a t 0 mulYZ10)*gen0+(HP.eval i j a t 0 mulYZ11)*gen1)+((HP.eval i j a t 0 mulYZ12)*gen2+(HP.eval i j a t 0 mulYZ13)*gen3))+(((HP.eval i j a t 0 mulYZ14)*gen4+(HP.eval i j a t 0 mulYZ15)*gen5)+((HP.eval i j a t 0 mulYZ17)*gen7+(HP.eval i j a t 0 mulYZ18)*gen8)))+((((HP.eval i j a t 0 mulYZ19)*gen9+(HP.eval i j a t 0 mulYZ110)*gen10)+((HP.eval i j a t 0 mulYZ111)*gen11+(HP.eval i j a t 0 mulYZ112)*gen12))+(((HP.eval i j a t 0 mulYZ114)*gen14+(HP.eval i j a t 0 mulYZ115)*gen15)+((HP.eval i j a t 0 mulYZ117)*gen17+(HP.eval i j a t 0 mulYZ119)*gen19))))
  have hW : 0 <= W := by unfold W; positivity
  have hB : 0 < B := by unfold B; positivity
  have hg : 0 <= 644049999963982775342660436285837094395404016635253671539200*(simpleTarget x y z w h A p q 2 (lo+hi)-simpleTarget x y z w h A p q 1 lo-simpleTarget x y z w h A p q 1 hi)*(1+i+j+t+a)-(1+2*i)*(B^3)^2*B*W :=
    residualYZ1 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have hh := (show 0 <= (1+2*i)*(B^3)^2*B*W by positivity).trans (sub_nonneg.mp hg)
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hh (by positivity)) (by positivity)
#print axioms coeffYZ1

theorem coeffYZ2 (i j a t : Real) (hi0 : 0 <= i) (hj0 : 0 <= j)
    (ha0 : 0 <= a) (ht0 : 0 <= t)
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
  let p := y*z
  let q := x*w
  0 <= simpleTarget x y z w h A p q 1 hi := by
  intro J B x y z w h A lo hi p q
  let gen0 : Real := -2*i^2*t-2*i*t+j^2+2*j*t+j-2*a*t+2*t^2
  have hgen0 : 0 <= gen0 := hs
  let gen1 : Real := w-z
  have hgen1 : 0 <= gen1 := ho
  let gen2 : Real := j+t-i
  have hgen2 : 0 <= gen2 := hd
  let gen3 : Real := j+j^2-2*t^2
  have hgen3 : 0 <= gen3 := hk
  let gen4 : Real := gen0^2
  have hgen4 : 0 <= gen4 := by unfold gen4; positivity
  let gen5 : Real := gen0^3
  have hgen5 : 0 <= gen5 := by unfold gen5; positivity
  let gen7 : Real := gen0*gen1
  have hgen7 : 0 <= gen7 := by unfold gen7; positivity
  let gen8 : Real := gen0*gen2
  have hgen8 : 0 <= gen8 := by unfold gen8; positivity
  let gen9 : Real := gen0*gen3
  have hgen9 : 0 <= gen9 := by unfold gen9; positivity
  let gen10 : Real := gen1*gen1
  have hgen10 : 0 <= gen10 := by unfold gen10; positivity
  let gen11 : Real := gen1*gen2
  have hgen11 : 0 <= gen11 := by unfold gen11; positivity
  let gen12 : Real := gen1*gen3
  have hgen12 : 0 <= gen12 := by unfold gen12; positivity
  let gen14 : Real := gen2*gen3
  have hgen14 : 0 <= gen14 := by unfold gen14; positivity
  let gen15 : Real := gen3*gen3
  have hgen15 : 0 <= gen15 := by unfold gen15; positivity
  let gen17 : Real := (i-j)^2
  have hgen17 : 0 <= gen17 := by unfold gen17; positivity
  let gen18 : Real := (j-t)^2
  have hgen18 : 0 <= gen18 := by unfold gen18; positivity
  have posmulYZ20 := HP.pos mulYZ20 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ21 := HP.pos mulYZ21 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ22 := HP.pos mulYZ22 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ23 := HP.pos mulYZ23 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ24 := HP.pos mulYZ24 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ25 := HP.pos mulYZ25 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ27 := HP.pos mulYZ27 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ28 := HP.pos mulYZ28 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ29 := HP.pos mulYZ29 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ210 := HP.pos mulYZ210 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ211 := HP.pos mulYZ211 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ212 := HP.pos mulYZ212 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ214 := HP.pos mulYZ214 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ215 := HP.pos mulYZ215 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ217 := HP.pos mulYZ217 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulYZ218 := HP.pos mulYZ218 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  let W : Real := (((((HP.eval i j a t 0 mulYZ20)*gen0+(HP.eval i j a t 0 mulYZ21)*gen1)+((HP.eval i j a t 0 mulYZ22)*gen2+(HP.eval i j a t 0 mulYZ23)*gen3))+(((HP.eval i j a t 0 mulYZ24)*gen4+(HP.eval i j a t 0 mulYZ25)*gen5)+((HP.eval i j a t 0 mulYZ27)*gen7+(HP.eval i j a t 0 mulYZ28)*gen8)))+((((HP.eval i j a t 0 mulYZ29)*gen9+(HP.eval i j a t 0 mulYZ210)*gen10)+((HP.eval i j a t 0 mulYZ211)*gen11+(HP.eval i j a t 0 mulYZ212)*gen12))+(((HP.eval i j a t 0 mulYZ214)*gen14+(HP.eval i j a t 0 mulYZ215)*gen15)+((HP.eval i j a t 0 mulYZ217)*gen17+(HP.eval i j a t 0 mulYZ218)*gen18))))
  have hW : 0 <= W := by unfold W; positivity
  have hB : 0 < B := by unfold B; positivity
  have hg : 0 <= 474709359943680379276040987999984274851970243114252460595380980120*(simpleTarget x y z w h A p q 1 hi)*(1+i+j+t+a)-(1+2*i)*(B^3)^2*B*W :=
    residualYZ2 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have hh := (show 0 <= (1+2*i)*(B^3)^2*B*W by positivity).trans (sub_nonneg.mp hg)
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hh (by positivity)) (by positivity)
#print axioms coeffYZ2
end Weber.Pack
