module

public import WeberCP2XY2
public import WeberCP2XY1
public import WeberCOUT0
public import WeberCGEOSOS
public import WeberCSOSTAIL1
public import WeberCSOSTAIL2
public import WeberCSOSTAIL3
public import WeberSharp

@[expose] public section

namespace Weber.Pack
set_option maxHeartbeats 3000000
theorem sharp_case (i j a t r : Real) (hr : 0 <= r) (hi0 : 0 <= i) (hj0 : 0 <= j)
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
  let b := 1+r
  let F := lo+r*hi
  0 <= r*(b*h*h-F)*(F-b*A-b*x*x)-(x*x+A)*b*(b*(z*z-y*y)-2*r*(hi-lo)) ->
  0 <= sharpTarget x y z w h A p q lo b F := by
  intro J B x y z w h A lo hi p q b F hg
  apply nonneg_of_mul_nonneg_right _ (show (0:Real)<2 by norm_num)
  change 0 <= 2*sharpTarget x y z w h A p q lo (1+r) (lo+r*hi)
  rw [sharp_interp]
  rcases le_total 1 (i+j+t+a) with he|he
  · have u := coeffOUT0 i j a t hi0 hj0 ha0 ht0 hs ho hd hk (sub_nonneg.mpr he)
    have v := coeffP2XY1 i j a t hi0 hj0 ha0 ht0 hs ho hd hk
    have m := coeffP2XY2 i j a t hi0 hj0 ha0 ht0 hs ho hd hk
    exact mul_nonneg (by positivity) (add_nonneg (add_nonneg u (mul_nonneg hr v))
      (mul_nonneg (sq_nonneg r) m))
  · have hB : 0 < B := by unfold B; positivity
    have hx : 0 < x := hB
    have hJ : 0 <= J := by unfold J; positivity
    have hy : 0 < y := by unfold y; positivity
    have hz : 0 < z := by unfold z; positivity
    have hw : 0 < w := by unfold w; positivity
    have hp : 0 < p := by unfold p; positivity
    have hq : 0 < q := by unfold q; positivity
    let corr : Real := 3111016727104680596437153222088194477176552689052053100173909303001015008724728392668310232980163945137529530609008168241061162716849431082717598985741407772125033913449389947691946920635254758032384240457414444246156846720136658037810043675350124544*j*a+24832635632318959811812881724235677985694526067301151707121185209751427080795420255692086294743960703383634551672579393410262772445100719459136074280725773567317430643352615720223781058513416792046129112284900150950985022837258419527288542681065861120*j^2*a+36993363187090054884622670099609974233105094616641097140687075215533851198217004329998673808669671046926232847541369819619474145453110075315166164603450044238509820871459707325872302657172768299331285090268713650558538039529779483441403990403149292352*j^3*a
    have hc : 0 <= corr := by unfold corr; positivity
    have hmix := cut_interp x y z h A lo hi r
    have hcut := le_trans hg hmix.le
    apply mix_positive (97219272722021268638661038190256077411767271532876659380434665718781719022647762270884694780630123285547797831531505257533161334901544721334924968304418992878907309795293435865373341269851711188512007514294201382692401460004270563681563864854691392*(1+i+j+t+a)*B^2) (corr*(y*w*(B^3)^2)*(w*(p+q)))
      r _ _ _ _ _ _ _ (by positivity) (by positivity) hr _ _ _ _ hcut
    · rw [← mul_assoc _ _ (w*(p+q)), ← mul_assoc _ corr]
      exact coeffGEOSOS i j a t hi0 hj0 ha0 ht0 hs ho hd hk
    · rw [← mul_assoc _ _ (w*(p+q)), ← mul_assoc _ corr]
      exact coeffSOSTAIL1 i j a t hi0 hj0 ha0 ht0 hs ho hd hk (sub_nonneg.mpr he)
    · rw [← mul_assoc _ _ (w*(p+q)), ← mul_assoc _ corr]
      exact coeffSOSTAIL2 i j a t hi0 hj0 ha0 ht0 hs ho hd hk (sub_nonneg.mpr he)
    · rw [← mul_assoc _ _ (w*(p+q)), ← mul_assoc _ corr]
      exact coeffSOSTAIL3 i j a t hi0 hj0 ha0 ht0 hs ho hd hk (sub_nonneg.mpr he)
end Weber.Pack
#print axioms Weber.Pack.sharp_case
