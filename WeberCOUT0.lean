module

public import WeberSharp
public import WeberOUT0

@[expose] public section

namespace Weber.Pack
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem coeffOUT0 (i j a t : Real) (hi0 : 0 <= i) (hj0 : 0 <= j)
    (ha0 : 0 <= a) (ht0 : 0 <= t)
    (hs : 0 <= -2*i^2*t-2*i*t+j^2+2*j*t+j-2*a*t+2*t^2)
    (ho : 0 <= 1+2*(a+i+i*i+j*(1+j+2*t))-(1+2*t)*(1+2*(j+t)))
    (hd : 0 <= j+t-i) (hk : 0 <= j+j^2-2*t^2)  (hcase : 0 <= i+j+t+a-1) :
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
  0 <= 2*(sharpTarget x y z w h A p q lo 1 lo) := by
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
  let gen9 : Real := i+j+t+a-1
  have hgen9 : 0 <= gen9 := hcase
  let gen12 : Real := gen0*gen2
  have hgen12 : 0 <= gen12 := by unfold gen12; positivity
  let gen15 : Real := gen1*gen2
  have hgen15 : 0 <= gen15 := by unfold gen15; positivity
  let gen16 : Real := gen1*gen3
  have hgen16 : 0 <= gen16 := by unfold gen16; positivity
  let gen17 : Real := gen2*gen2
  have hgen17 : 0 <= gen17 := by unfold gen17; positivity
  let gen18 : Real := gen2*gen3
  have hgen18 : 0 <= gen18 := by unfold gen18; positivity
  let gen19 : Real := gen3*gen3
  have hgen19 : 0 <= gen19 := by unfold gen19; positivity
  let gen21 : Real := (i-j)^2
  have hgen21 : 0 <= gen21 := by unfold gen21; positivity
  let gen22 : Real := (j-t)^2
  have hgen22 : 0 <= gen22 := by unfold gen22; positivity
  let gen23 : Real := (a-t)^2
  have hgen23 : 0 <= gen23 := by unfold gen23; positivity
  let gen24 : Real := (i-2*t)^2
  have hgen24 : 0 <= gen24 := by unfold gen24; positivity
  let gen25 : Real := (a-2*t)^2
  have hgen25 : 0 <= gen25 := by unfold gen25; positivity
  have posmulOUT00 := HP.pos mulOUT00 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT01 := HP.pos mulOUT01 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT02 := HP.pos mulOUT02 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT03 := HP.pos mulOUT03 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT04 := HP.pos mulOUT04 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT05 := HP.pos mulOUT05 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT06 := HP.pos mulOUT06 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT07 := HP.pos mulOUT07 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT08 := HP.pos mulOUT08 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT09 := HP.pos mulOUT09 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT012 := HP.pos mulOUT012 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT015 := HP.pos mulOUT015 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT016 := HP.pos mulOUT016 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT017 := HP.pos mulOUT017 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT018 := HP.pos mulOUT018 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT019 := HP.pos mulOUT019 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT021 := HP.pos mulOUT021 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT022 := HP.pos mulOUT022 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT023 := HP.pos mulOUT023 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT024 := HP.pos mulOUT024 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulOUT025 := HP.pos mulOUT025 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  let W : Real := (((((HP.eval i j a t 0 mulOUT00)*gen0+(HP.eval i j a t 0 mulOUT01)*gen1)+((HP.eval i j a t 0 mulOUT02)*gen2+((HP.eval i j a t 0 mulOUT03)*gen3+(HP.eval i j a t 0 mulOUT04)*gen4)))+(((HP.eval i j a t 0 mulOUT05)*gen5+(HP.eval i j a t 0 mulOUT06)*gen6)+((HP.eval i j a t 0 mulOUT07)*gen7+((HP.eval i j a t 0 mulOUT08)*gen8+(HP.eval i j a t 0 mulOUT09)*gen9))))+((((HP.eval i j a t 0 mulOUT012)*gen12+(HP.eval i j a t 0 mulOUT015)*gen15)+((HP.eval i j a t 0 mulOUT016)*gen16+((HP.eval i j a t 0 mulOUT017)*gen17+(HP.eval i j a t 0 mulOUT018)*gen18)))+(((HP.eval i j a t 0 mulOUT019)*gen19+((HP.eval i j a t 0 mulOUT021)*gen21+(HP.eval i j a t 0 mulOUT022)*gen22))+((HP.eval i j a t 0 mulOUT023)*gen23+((HP.eval i j a t 0 mulOUT024)*gen24+(HP.eval i j a t 0 mulOUT025)*gen25)))))
  have hW : 0 <= W := by unfold W; positivity
  have hg : 0 <= 1161524594287835526421177700901920949768569188723328532482014761698787028394344820928738279359726310197012105768572213381750350656791039917558600684324081519536863755149301687963453060486977430719199582278242108247016899031668456169354317663561877058683560262431622943611588629239881*(2*(sharpTarget x y z w h A p q lo 1 lo))*(1+i+j+t+a)-scale*fac*W :=
    residualOUT0 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have hh := (show 0 <= scale*fac*W by positivity).trans (sub_nonneg.mp hg)
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hh (by positivity)) (by positivity)
#print axioms coeffOUT0
end Weber.Pack
