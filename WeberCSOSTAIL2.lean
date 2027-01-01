module

public import WeberSharp
public import WeberSOSTAIL2

@[expose] public section

namespace Weber.Pack
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem coeffSOSTAIL2 (i j a t : Real) (hi0 : 0 <= i) (hj0 : 0 <= j)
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
  let val := (sharpTarget x y z w h A p q lo 2 (lo+hi)-2*(sharpTarget x y z w h A p q lo 1 lo)-2*(sharpTarget x y z w h A p q lo 1 hi))+2*(sharpTarget x y z w h A p q lo 1 hi)
  let scale := y*w*(B^3)^2
  let fac := w*(p+q)
  let tot := 1+i+j+t+a
  let geom := (h*h-lo)*(hi-A-x*x)+(h*h-hi)*(lo-A-x*x)-(x*x+A)*(z*z-y*y-2*(hi-lo))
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
  have posmulSOSTAIL20 := HP.pos mulSOSTAIL20 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL21 := HP.pos mulSOSTAIL21 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL22 := HP.pos mulSOSTAIL22 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL23 := HP.pos mulSOSTAIL23 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL24 := HP.pos mulSOSTAIL24 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL25 := HP.pos mulSOSTAIL25 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL26 := HP.pos mulSOSTAIL26 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL27 := HP.pos mulSOSTAIL27 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL28 := HP.pos mulSOSTAIL28 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL29 := HP.pos mulSOSTAIL29 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL210 := HP.pos mulSOSTAIL210 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL211 := HP.pos mulSOSTAIL211 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL213 := HP.pos mulSOSTAIL213 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL214 := HP.pos mulSOSTAIL214 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL217 := HP.pos mulSOSTAIL217 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL218 := HP.pos mulSOSTAIL218 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL220 := HP.pos mulSOSTAIL220 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL221 := HP.pos mulSOSTAIL221 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL222 := HP.pos mulSOSTAIL222 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL223 := HP.pos mulSOSTAIL223 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL224 := HP.pos mulSOSTAIL224 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL226 := HP.pos mulSOSTAIL226 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL227 := HP.pos mulSOSTAIL227 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL228 := HP.pos mulSOSTAIL228 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL229 := HP.pos mulSOSTAIL229 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL230 := HP.pos mulSOSTAIL230 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL231 := HP.pos mulSOSTAIL231 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL232 := HP.pos mulSOSTAIL232 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL233 := HP.pos mulSOSTAIL233 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL234 := HP.pos mulSOSTAIL234 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL235 := HP.pos mulSOSTAIL235 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL236 := HP.pos mulSOSTAIL236 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have posmulSOSTAIL237 := HP.pos mulSOSTAIL237 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  let W : Real := ((((((HP.eval i j a t 0 mulSOSTAIL20)*gen0+(HP.eval i j a t 0 mulSOSTAIL21)*gen1)+((HP.eval i j a t 0 mulSOSTAIL22)*gen2+(HP.eval i j a t 0 mulSOSTAIL23)*gen3))+(((HP.eval i j a t 0 mulSOSTAIL24)*gen4+(HP.eval i j a t 0 mulSOSTAIL25)*gen5)+((HP.eval i j a t 0 mulSOSTAIL26)*gen6+(HP.eval i j a t 0 mulSOSTAIL27)*gen7)))+((((HP.eval i j a t 0 mulSOSTAIL28)*gen8+(HP.eval i j a t 0 mulSOSTAIL29)*gen9)+((HP.eval i j a t 0 mulSOSTAIL210)*gen10+(HP.eval i j a t 0 mulSOSTAIL211)*gen11))+(((HP.eval i j a t 0 mulSOSTAIL213)*gen13+(HP.eval i j a t 0 mulSOSTAIL214)*gen14)+((HP.eval i j a t 0 mulSOSTAIL217)*gen17+(HP.eval i j a t 0 mulSOSTAIL218)*gen18))))+(((((HP.eval i j a t 0 mulSOSTAIL220)*gen20+(HP.eval i j a t 0 mulSOSTAIL221)*gen21)+((HP.eval i j a t 0 mulSOSTAIL222)*gen22+(HP.eval i j a t 0 mulSOSTAIL223)*gen23))+(((HP.eval i j a t 0 mulSOSTAIL224)*gen24+(HP.eval i j a t 0 mulSOSTAIL226)*gen26)+((HP.eval i j a t 0 mulSOSTAIL227)*gen27+(HP.eval i j a t 0 mulSOSTAIL228)*gen28)))+((((HP.eval i j a t 0 mulSOSTAIL229)*gen29+(HP.eval i j a t 0 mulSOSTAIL230)*gen30)+((HP.eval i j a t 0 mulSOSTAIL231)*gen31+(HP.eval i j a t 0 mulSOSTAIL232)*gen32))+(((HP.eval i j a t 0 mulSOSTAIL233)*gen33+(HP.eval i j a t 0 mulSOSTAIL234)*gen34)+((HP.eval i j a t 0 mulSOSTAIL235)*gen35+((HP.eval i j a t 0 mulSOSTAIL236)*gen36+(HP.eval i j a t 0 mulSOSTAIL237)*gen37))))))
  have hW : 0 <= W := by unfold W; positivity
  have hg : 0 <= 5273290137343885810131100115571381869957457467541601818868030410355814600451040753767876160379699525489047950588976085216827002246301858139856000*(97219272722021268638661038190256077411767271532876659380434665718781719022647762270884694780630123285547797831531505257533161334901544721334924968304418992878907309795293435865373341269851711188512007514294201382692401460004270563681563864854691392*tot*B^2*val-geom*corr*scale*fac)-2*B*scale*W :=
    residualSOSTAIL2 i j a t 0 hi0 hj0 ha0 ht0 le_rfl
  have hh := (show 0 <= 2*B*scale*W by positivity).trans (sub_nonneg.mp hg)
  exact nonneg_of_mul_nonneg_right hh (by positivity)
#print axioms coeffSOSTAIL2
end Weber.Pack
