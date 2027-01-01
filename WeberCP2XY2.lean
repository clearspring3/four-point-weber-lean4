module

public import WeberSharp
public import WeberP2XY2

@[expose] public section

namespace Weber.Pack
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem coeffP2XY2 (i j a t : Real) (hi0 : 0 <= i) (hj0 : 0 <= j)
    (ha0 : 0 <= a) (ht0 : 0 <= t)
    (hs : 0 <= -2*i^2*t-2*i*t+j^2+2*j*t+j-2*a*t+2*t^2)
    (ho : 0 <= 1+2*(a+i+i*i+j*(1+j+2*t))-(1+2*t)*(1+2*(j+t)))
    (hd : 0 <= j+t-i) (hk : 0 <= j+j^2-2*t^2)  :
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
  let p := x*y
  let q := z*w
  0 <= 2*(sharpTarget x y z w h A p q lo 1 hi) := by
  intro J B x y z w h A lo hi p q
  let scale := y*w*(B^3)^2
  let fac := w*(p+q)
  have hB : 0 < B := by unfold B; positivity
  have hx : 0 < x := hB
  have hJ : 0 <= J := by unfold J; positivity
  have hpy : 0 < y := by unfold y; positivity
  have hpz : 0 < z := by unfold z; positivity
  have hpw : 0 < w := by unfold w; positivity
  have hpp : 0 < p := by unfold p; positivity
  have hpq : 0 < q := by unfold q; positivity
  have hpscale : 0 < scale := by unfold scale; positivity
  have hpfac : 0 < fac := by unfold fac; positivity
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
  let gen6 : Real := gen1^2
  have hgen6 : 0 <= gen6 := by unfold gen6; positivity
  let gen7 : Real := gen1*gen0
  have hgen7 : 0 <= gen7 := by unfold gen7; positivity
  let gen8 : Real := gen0*gen1^2
  have hgen8 : 0 <= gen8 := by unfold gen8; positivity
  let gen11 : Real := gen0*gen2
  have hgen11 : 0 <= gen11 := by unfold gen11; positivity
  let gen12 : Real := gen0*gen3
  have hgen12 : 0 <= gen12 := by unfold gen12; positivity
  let gen14 : Real := gen1*gen2
  have hgen14 : 0 <= gen14 := by unfold gen14; positivity
  let gen15 : Real := gen1*gen3
  have hgen15 : 0 <= gen15 := by unfold gen15; positivity
  let gen17 : Real := gen2*gen3
  have hgen17 : 0 <= gen17 := by unfold gen17; positivity
  let gen18 : Real := gen3*gen3
  have hgen18 : 0 <= gen18 := by unfold gen18; positivity
  let gen22 : Real := (a-t)^2
  have hgen22 : 0 <= gen22 := by unfold gen22; positivity
  let gen24 : Real := (a-2*t)^2
  have hgen24 : 0 <= gen24 := by unfold gen24; positivity
  have posmulP2XY20 := HP.pos mulP2XY20 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY21 := HP.pos mulP2XY21 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY22 := HP.pos mulP2XY22 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY23 := HP.pos mulP2XY23 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY24 := HP.pos mulP2XY24 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY25 := HP.pos mulP2XY25 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY26 := HP.pos mulP2XY26 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY27 := HP.pos mulP2XY27 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY28 := HP.pos mulP2XY28 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY211 := HP.pos mulP2XY211 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY212 := HP.pos mulP2XY212 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY214 := HP.pos mulP2XY214 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY215 := HP.pos mulP2XY215 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY217 := HP.pos mulP2XY217 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY218 := HP.pos mulP2XY218 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY222 := HP.pos mulP2XY222 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY224 := HP.pos mulP2XY224 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  let W : Real := (((((HP.eval i j a t 0 mulP2XY20)*gen0+(HP.eval i j a t 0 mulP2XY21)*gen1)+((HP.eval i j a t 0 mulP2XY22)*gen2+(HP.eval i j a t 0 mulP2XY23)*gen3))+(((HP.eval i j a t 0 mulP2XY24)*gen4+(HP.eval i j a t 0 mulP2XY25)*gen5)+((HP.eval i j a t 0 mulP2XY26)*gen6+(HP.eval i j a t 0 mulP2XY27)*gen7)))+((((HP.eval i j a t 0 mulP2XY28)*gen8+(HP.eval i j a t 0 mulP2XY211)*gen11)+((HP.eval i j a t 0 mulP2XY212)*gen12+(HP.eval i j a t 0 mulP2XY214)*gen14))+(((HP.eval i j a t 0 mulP2XY215)*gen15+(HP.eval i j a t 0 mulP2XY217)*gen17)+((HP.eval i j a t 0 mulP2XY218)*gen18+((HP.eval i j a t 0 mulP2XY222)*gen22+(HP.eval i j a t 0 mulP2XY224)*gen24)))))
  have hW : 0 <= W := by unfold W; positivity
  have hg : 0 <= 102217979899760366555220698730344835644679420636133369664262122755118826922288949655580495715599465131018038743530536064*(2*(sharpTarget x y z w h A p q lo 1 hi))*(1+i+j+t+a)-2*scale*W :=
    residualP2XY2 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have hh := (show 0 <= 2*scale*W by positivity).trans (sub_nonneg.mp hg)
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hh (by positivity)) (by positivity)
#print axioms coeffP2XY2
end Weber.Pack
