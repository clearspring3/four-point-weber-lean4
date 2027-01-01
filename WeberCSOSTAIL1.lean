module

public import WeberSharp
public import WeberSOSTAIL1

@[expose] public section

namespace Weber.Pack
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem coeffSOSTAIL1 (i j a t : Real) (hi0 : 0 <= i) (hj0 : 0 <= j)
    (ha0 : 0 <= a) (ht0 : 0 <= t)
    (hs : 0 <= -2*i^2*t-2*i*t+j^2+2*j*t+j-2*a*t+2*t^2)
    (ho : 0 <= 1+2*(a+i+i*i+j*(1+j+2*t))-(1+2*t)*(1+2*(j+t)))
    (hd : 0 <= j+t-i) (hk : 0 <= j+j^2-2*t^2)  (hcase : 0 <= 1-(i+j+t+a)) :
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
  let val := (sharpTarget x y z w h A p q lo 2 (lo+hi)-2*(sharpTarget x y z w h A p q lo 1 lo)-2*(sharpTarget x y z w h A p q lo 1 hi))+2*(sharpTarget x y z w h A p q lo 1 lo)
  let scale := y*w*(B^3)^2
  let fac := w*(p+q)
  let tot := 1+i+j+t+a
  let geom := (h*h-lo)*(lo-A-x*x)-(x*x+A)*(2*(z*z-y*y)-2*(hi-lo))
  let corr := 3111016727104680596437153222088194477176552689052053100173909303001015008724728392668310232980163945137529530609008168241061162716849431082717598985741407772125033913449389947691946920635254758032384240457414444246156846720136658037810043675350124544*j*a+24832635632318959811812881724235677985694526067301151707121185209751427080795420255692086294743960703383634551672579393410262772445100719459136074280725773567317430643352615720223781058513416792046129112284900150950985022837258419527288542681065861120*j^2*a+36993363187090054884622670099609974233105094616641097140687075215533851198217004329998673808669671046926232847541369819619474145453110075315166164603450044238509820871459707325872302657172768299331285090268713650558538039529779483441403990403149292352*j^3*a
  0 <= 97219272722021268638661038190256077411767271532876659380434665718781719022647762270884694780630123285547797831531505257533161334901544721334924968304418992878907309795293435865373341269851711188512007514294201382692401460004270563681563864854691392*tot*B^2*val-geom*corr*scale*fac := by
  intro J B x y z w h A lo hi p q val scale fac tot geom corr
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
  let gen4 : Real := gen1^2
  have hgen4 : 0 <= gen4 := by unfold gen4; positivity
  let gen5 : Real := (gen1-2*i)^2
  have hgen5 : 0 <= gen5 := by unfold gen5; positivity
  let gen6 : Real := (gen1-4*i)^2
  have hgen6 : 0 <= gen6 := by unfold gen6; positivity
  let gen7 : Real := (gen1-i)^2
  have hgen7 : 0 <= gen7 := by unfold gen7; positivity
  let gen8 : Real := (gen1-2*a)^2
  have hgen8 : 0 <= gen8 := by unfold gen8; positivity
  let gen9 : Real := 1-(i+j+t+a)
  have hgen9 : 0 <= gen9 := hcase
  let gen10 : Real := gen0^2
  have hgen10 : 0 <= gen10 := by unfold gen10; positivity
  let gen11 : Real := gen0^3
  have hgen11 : 0 <= gen11 := by unfold gen11; positivity
  let gen13 : Real := gen1*gen0
  have hgen13 : 0 <= gen13 := by unfold gen13; positivity
  let gen14 : Real := gen0*gen1^2
  have hgen14 : 0 <= gen14 := by unfold gen14; positivity
  let gen17 : Real := gen0*gen2
  have hgen17 : 0 <= gen17 := by unfold gen17; positivity
  let gen18 : Real := gen0*gen3
  have hgen18 : 0 <= gen18 := by unfold gen18; positivity
  let gen20 : Real := gen1*gen2
  have hgen20 : 0 <= gen20 := by unfold gen20; positivity
  let gen21 : Real := gen1*gen3
  have hgen21 : 0 <= gen21 := by unfold gen21; positivity
  let gen22 : Real := gen2*gen2
  have hgen22 : 0 <= gen22 := by unfold gen22; positivity
  let gen23 : Real := gen2*gen3
  have hgen23 : 0 <= gen23 := by unfold gen23; positivity
  let gen24 : Real := gen3*gen3
  have hgen24 : 0 <= gen24 := by unfold gen24; positivity
  let gen26 : Real := (i-j)^2
  have hgen26 : 0 <= gen26 := by unfold gen26; positivity
  let gen27 : Real := (j-t)^2
  have hgen27 : 0 <= gen27 := by unfold gen27; positivity
  let gen28 : Real := (a-t)^2
  have hgen28 : 0 <= gen28 := by unfold gen28; positivity
  let gen29 : Real := (i-2*t)^2
  have hgen29 : 0 <= gen29 := by unfold gen29; positivity
  let gen30 : Real := (a-2*t)^2
  have hgen30 : 0 <= gen30 := by unfold gen30; positivity
  let gen31 : Real := (i-t)^2
  have hgen31 : 0 <= gen31 := by unfold gen31; positivity
  let gen32 : Real := (i+a-2*t)^2
  have hgen32 : 0 <= gen32 := by unfold gen32; positivity
  let gen33 : Real := (2*a-t)^2
  have hgen33 : 0 <= gen33 := by unfold gen33; positivity
  let gen34 : Real := (i-a)^2
  have hgen34 : 0 <= gen34 := by unfold gen34; positivity
  let gen35 : Real := (gen1-a)^2
  have hgen35 : 0 <= gen35 := by unfold gen35; positivity
  let gen36 : Real := (gen1-i-a)^2
  have hgen36 : 0 <= gen36 := by unfold gen36; positivity
  let gen37 : Real := (gen1-2*i-2*a)^2
  have hgen37 : 0 <= gen37 := by unfold gen37; positivity
  have posmulSOSTAIL10 := HP.pos mulSOSTAIL10 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL11 := HP.pos mulSOSTAIL11 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL12 := HP.pos mulSOSTAIL12 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL13 := HP.pos mulSOSTAIL13 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL14 := HP.pos mulSOSTAIL14 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL15 := HP.pos mulSOSTAIL15 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL16 := HP.pos mulSOSTAIL16 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL17 := HP.pos mulSOSTAIL17 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL18 := HP.pos mulSOSTAIL18 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL19 := HP.pos mulSOSTAIL19 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL110 := HP.pos mulSOSTAIL110 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL111 := HP.pos mulSOSTAIL111 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL113 := HP.pos mulSOSTAIL113 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL114 := HP.pos mulSOSTAIL114 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL117 := HP.pos mulSOSTAIL117 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL118 := HP.pos mulSOSTAIL118 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL120 := HP.pos mulSOSTAIL120 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL121 := HP.pos mulSOSTAIL121 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL122 := HP.pos mulSOSTAIL122 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL123 := HP.pos mulSOSTAIL123 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL124 := HP.pos mulSOSTAIL124 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL126 := HP.pos mulSOSTAIL126 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL127 := HP.pos mulSOSTAIL127 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL128 := HP.pos mulSOSTAIL128 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL129 := HP.pos mulSOSTAIL129 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL130 := HP.pos mulSOSTAIL130 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL131 := HP.pos mulSOSTAIL131 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL132 := HP.pos mulSOSTAIL132 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL133 := HP.pos mulSOSTAIL133 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL134 := HP.pos mulSOSTAIL134 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL135 := HP.pos mulSOSTAIL135 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL136 := HP.pos mulSOSTAIL136 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL137 := HP.pos mulSOSTAIL137 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  let W : Real := ((((((HP.eval i j a t 0 mulSOSTAIL10)*gen0+(HP.eval i j a t 0 mulSOSTAIL11)*gen1)+((HP.eval i j a t 0 mulSOSTAIL12)*gen2+(HP.eval i j a t 0 mulSOSTAIL13)*gen3))+(((HP.eval i j a t 0 mulSOSTAIL14)*gen4+(HP.eval i j a t 0 mulSOSTAIL15)*gen5)+((HP.eval i j a t 0 mulSOSTAIL16)*gen6+(HP.eval i j a t 0 mulSOSTAIL17)*gen7)))+((((HP.eval i j a t 0 mulSOSTAIL18)*gen8+(HP.eval i j a t 0 mulSOSTAIL19)*gen9)+((HP.eval i j a t 0 mulSOSTAIL110)*gen10+(HP.eval i j a t 0 mulSOSTAIL111)*gen11))+(((HP.eval i j a t 0 mulSOSTAIL113)*gen13+(HP.eval i j a t 0 mulSOSTAIL114)*gen14)+((HP.eval i j a t 0 mulSOSTAIL117)*gen17+(HP.eval i j a t 0 mulSOSTAIL118)*gen18))))+(((((HP.eval i j a t 0 mulSOSTAIL120)*gen20+(HP.eval i j a t 0 mulSOSTAIL121)*gen21)+((HP.eval i j a t 0 mulSOSTAIL122)*gen22+(HP.eval i j a t 0 mulSOSTAIL123)*gen23))+(((HP.eval i j a t 0 mulSOSTAIL124)*gen24+(HP.eval i j a t 0 mulSOSTAIL126)*gen26)+((HP.eval i j a t 0 mulSOSTAIL127)*gen27+(HP.eval i j a t 0 mulSOSTAIL128)*gen28)))+((((HP.eval i j a t 0 mulSOSTAIL129)*gen29+(HP.eval i j a t 0 mulSOSTAIL130)*gen30)+((HP.eval i j a t 0 mulSOSTAIL131)*gen31+(HP.eval i j a t 0 mulSOSTAIL132)*gen32))+(((HP.eval i j a t 0 mulSOSTAIL133)*gen33+(HP.eval i j a t 0 mulSOSTAIL134)*gen34)+((HP.eval i j a t 0 mulSOSTAIL135)*gen35+((HP.eval i j a t 0 mulSOSTAIL136)*gen36+(HP.eval i j a t 0 mulSOSTAIL137)*gen37))))))
  have hW : 0 <= W := by unfold W; positivity
  have hg : 0 <= 105497184199556922794728680483947998617891195338665503212354377486562069575637081548636444785142899187412224358323108895408871328851767964195524762569416377919940967039506793887083503038516280609934656000*(97219272722021268638661038190256077411767271532876659380434665718781719022647762270884694780630123285547797831531505257533161334901544721334924968304418992878907309795293435865373341269851711188512007514294201382692401460004270563681563864854691392*tot*B^2*val-geom*corr*scale*fac)-2*B*scale*W :=
    residualSOSTAIL1 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have hh := (show 0 <= 2*B*scale*W by positivity).trans (sub_nonneg.mp hg)
  exact nonneg_of_mul_nonneg_right hh (by positivity)
#print axioms coeffSOSTAIL1
end Weber.Pack
