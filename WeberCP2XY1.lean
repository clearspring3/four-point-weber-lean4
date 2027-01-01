module

public import WeberSharp
public import WeberP2XY1

@[expose] public section

namespace Weber.Pack
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem coeffP2XY1 (i j a t : Real) (hi0 : 0 <= i) (hj0 : 0 <= j)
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
  0 <= (sharpTarget x y z w h A p q lo 2 (lo+hi)-2*(sharpTarget x y z w h A p q lo 1 lo)-2*(sharpTarget x y z w h A p q lo 1 hi)) := by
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
  let gen14 : Real := gen1*gen2
  have hgen14 : 0 <= gen14 := by unfold gen14; positivity
  let gen15 : Real := gen1*gen3
  have hgen15 : 0 <= gen15 := by unfold gen15; positivity
  let gen16 : Real := gen2*gen2
  have hgen16 : 0 <= gen16 := by unfold gen16; positivity
  let gen17 : Real := gen2*gen3
  have hgen17 : 0 <= gen17 := by unfold gen17; positivity
  let gen18 : Real := gen3*gen3
  have hgen18 : 0 <= gen18 := by unfold gen18; positivity
  let gen20 : Real := (i-j)^2
  have hgen20 : 0 <= gen20 := by unfold gen20; positivity
  let gen21 : Real := (j-t)^2
  have hgen21 : 0 <= gen21 := by unfold gen21; positivity
  let gen22 : Real := (a-t)^2
  have hgen22 : 0 <= gen22 := by unfold gen22; positivity
  let gen24 : Real := (a-2*t)^2
  have hgen24 : 0 <= gen24 := by unfold gen24; positivity
  have posmulP2XY10 := HP.pos mulP2XY10 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY11 := HP.pos mulP2XY11 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY13 := HP.pos mulP2XY13 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY14 := HP.pos mulP2XY14 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY15 := HP.pos mulP2XY15 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY16 := HP.pos mulP2XY16 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY17 := HP.pos mulP2XY17 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY18 := HP.pos mulP2XY18 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY111 := HP.pos mulP2XY111 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY114 := HP.pos mulP2XY114 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY115 := HP.pos mulP2XY115 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY116 := HP.pos mulP2XY116 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY117 := HP.pos mulP2XY117 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY118 := HP.pos mulP2XY118 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY120 := HP.pos mulP2XY120 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY121 := HP.pos mulP2XY121 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY122 := HP.pos mulP2XY122 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulP2XY124 := HP.pos mulP2XY124 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  let W : Real := (((((HP.eval i j a t 0 mulP2XY10)*gen0+(HP.eval i j a t 0 mulP2XY11)*gen1)+((HP.eval i j a t 0 mulP2XY13)*gen3+(HP.eval i j a t 0 mulP2XY14)*gen4))+(((HP.eval i j a t 0 mulP2XY15)*gen5+(HP.eval i j a t 0 mulP2XY16)*gen6)+((HP.eval i j a t 0 mulP2XY17)*gen7+((HP.eval i j a t 0 mulP2XY18)*gen8+(HP.eval i j a t 0 mulP2XY111)*gen11))))+((((HP.eval i j a t 0 mulP2XY114)*gen14+(HP.eval i j a t 0 mulP2XY115)*gen15)+((HP.eval i j a t 0 mulP2XY116)*gen16+(HP.eval i j a t 0 mulP2XY117)*gen17))+(((HP.eval i j a t 0 mulP2XY118)*gen18+(HP.eval i j a t 0 mulP2XY120)*gen20)+((HP.eval i j a t 0 mulP2XY121)*gen21+((HP.eval i j a t 0 mulP2XY122)*gen22+(HP.eval i j a t 0 mulP2XY124)*gen24)))))
  have hW : 0 <= W := by unfold W; positivity
  have hg : 0 <= 6298833429411499564902873164856204811606192057101525470685151887479420824904909223549404920598299302057021357120356290353928247641807434140408991974953467534558734382888743627375040*((sharpTarget x y z w h A p q lo 2 (lo+hi)-2*(sharpTarget x y z w h A p q lo 1 lo)-2*(sharpTarget x y z w h A p q lo 1 hi)))*(1+i+j+t+a)-2*scale*W :=
    residualP2XY1 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have hh := (show 0 <= 2*scale*W by positivity).trans (sub_nonneg.mp hg)
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hh (by positivity)) (by positivity)
#print axioms coeffP2XY1
end Weber.Pack
