module

public import WeberRegion

@[expose] public section

namespace Weber
open Pack
set_option maxHeartbeats 4000000

def Realizes (goal : Prop) (x y z w h A : ℝ) : Prop :=
  ∃ (s : Frame) (L F J : ℝ), s.Scaled h A L F J ∧
    s.d 0 = x ∧ s.d 1 = y ∧ s.d 2 = z ∧ s.d 3 = w ∧
    A+(x^2+y^2)/2 ≤ F ∧ F ≤ 2*x*h-x^2-A ∧ F ≤ h^2-A-(w-h)^2 ∧
    (s.cost ≤ J → goal)

theorem realize_minus (goal : Prop) (i j a t : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (ha : 0 ≤ a) (ht : 0 ≤ t) :
    let J := i+j
    let d := i+i*i+J+J*J
    let B := 1+t
    let x := 4*B
    let y := x*(1+2*i)
    let z := x*(1+2*J)
    let w := x+8*B*B*(a+d)+8*t+6*t*t
    let h := 4+2*t+4*B*B*(a+d)+4*t+3*t*t
    let A := x*x*a
    Realizes goal x y z w h A → goal := by
  intro J d B x y z w h A H
  obtain ⟨s,L,F,R,sc,hx,hy,hz,hw,hl,_,hu,fin⟩ := H
  apply fin
  apply s.caseI _ _ _ _ _ sc
  rw [hx,hy,hz,hw]
  let lo := A+x*x*(1+2*i*(1+i))
  let top := A+x*x*(1+2*d)+8*t*(2+t)
  have he : lo = A+(x^2+y^2)/2 := by unfold lo y; ring
  have hh : top = h^2-A-(w-h)^2 := by
    unfold top h A w x B d J
    ring
  exact first_closed x y z w h A lo top F (he.trans_le hl) (hu.trans_eq hh.symm)
    (fun r hr => first_full i j a t r hi hj ha ht hr)

theorem realize_plus (goal : Prop) (i j a t : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (ha : 0 ≤ a) (ht : 0 ≤ t) :
    let J := j+t
    let B := 1+2*t
    let x := B
    let y := x*(1+2*i)
    let z := x*(1+2*J)
    let w := 1+2*(a+i+i*i+j*(1+j+2*t))
    let h := 1+i+i^2+j^2+2*j*t+j+a+2*t^2+2*t
    let A := x*x*a
    Realizes goal x y z w h A → goal := by
  intro J B x y z w h A H
  obtain ⟨s,L,F,R,sc,hx,hy,hz,hw,hl,hu,_,fin⟩ := H
  let lo := A+x*x*(1+2*i*(1+i))
  let top := B*(w+B*(B-1))-A
  have he : lo = A+(x^2+y^2)/2 := by unfold lo y; ring
  have hh : top = 2*x*h-x^2-A := by unfold top h w x B; ring
  have hlo : s.low A = lo := by unfold Frame.low; rw [hx,hy,he]
  have hhi : s.upper h A = top := by unfold Frame.upper; rw [hx,hh]
  have h0 := he.trans_le hl
  have h1 := hu.trans_eq hh.symm
  have hor : z ≤ w := by rw [← hz,← hw]; exact s.ord (by decide)
  have hpos : 0 < x := by unfold x B; positivity
  have hord : 0 ≤ j+t-i := by
    have e : y ≤ z := by rw [← hy,← hz]; exact s.ord (by decide)
    have := le_of_mul_le_mul_left e hpos
    unfold J at this
    linarith
  have hg : 0 ≤ j+j^2-2*t^2 :=
    positive_coordinates i j t a x y z w h A top lo rfl rfl rfl (by unfold w; ring)
      (by unfold h w x B; ring) (by unfold A;ring) hh he ht hor (h0.trans h1)
  have hs : 0 ≤ -2*i^2*t-2*i*t+j^2+2*j*t+j-2*a*t+2*t^2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2*x by positivity)
    convert sub_nonneg.mpr (h0.trans h1) using 1
    unfold top lo w A x B
    ring
  apply fin
  apply s.caseII _ _ _ _ _ sc
  rw [hx,hy,hz,hw,hlo]
  apply second_closed i j a t F hi hj ha ht hs (sub_nonneg.mpr hor) hord hg _ h0 h1
  intro hp r hr hi'
  have hh' := s.cut_from_rows h A L F R sc (hhi.symm ▸ h1) hp r hr
  rw [hlo,hhi,hx,hy,hz] at hh'
  exact hh' hi'
end Weber
#print axioms Weber.realize_minus
#print axioms Weber.realize_plus
namespace Weber
set_option maxHeartbeats 4000000
theorem all_scales (goal : Prop) (x y z w : ℝ)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hzw : z ≤ w) (hw : w < 2)
    (build : ∀ h : ℝ, 0 < h → Realizes goal (h*x) (h*y) (h*z) (h*w) h
      (h^2-((h*x)^2+(h*y)^2+(h*z)^2+(h*w)^2)/4)) : goal := by
  let h := 1/x
  let i := (h*y-1)/2
  let J := (h*z-1)/2
  let n := (h*w-1)/2
  let δ := h-1-n
  let a := h^2-((h*x)^2+(h*y)^2+(h*z)^2+(h*w)^2)/4
  have hp : 0 < h := by unfold h; positivity
  have ex : h*x=1 := one_div_mul_cancel hx.ne'
  have ey : h*y=1+2*i := by unfold i; ring
  have ez : h*z=1+2*J := by unfold J; ring
  have ew : h*w=1+2*n := by unfold n; ring
  have eh : h=1+n+δ := by unfold δ; ring
  have hi : 0 ≤ i := by linarith [mul_le_mul_of_nonneg_left hxy hp.le]
  have hij : i ≤ J := by linarith [mul_le_mul_of_nonneg_left hyz hp.le]
  have hjn : J ≤ n := by linarith [mul_le_mul_of_nonneg_left hzw hp.le]
  have hn := (hi.trans hij).trans hjn
  have ea : a = (1+n+δ)^2-(1+(1+2*i)^2+(1+2*J)^2+(1+2*n)^2)/4 := by
    unfold a
    rw [ex,ey,ez,ew,one_pow,← eh]
  have H : Realizes goal 1 (1+2*i) (1+2*J) (1+2*n) h a := by
    rw [← ey,← ez,← ew,← ex]
    exact build h hp
  obtain ⟨s,L,F,R,sc,_,_,_,_,hl,hu,_,_⟩ := H
  have ha : 0 ≤ a := sc.ha.le
  have scaled (B : ℝ) (hB : 0 < B) :
      Realizes goal B (B*(1+2*i)) (B*(1+2*J)) (B*(1+2*n)) (B*(1+n+δ)) (B*B*a) := by
    have H := build (B*h) (mul_pos hB hp)
    have eq : (B*h)^2-((B*h*x)^2+(B*h*y)^2+(B*h*z)^2+(B*h*w)^2)/4 = B*B*a := by
      unfold a; ring
    rw [eq,mul_assoc B h x,mul_assoc B h y,mul_assoc B h z,mul_assoc B h w,
      ex,ey,ez,ew,mul_one] at H
    rwa [← eh]
  rcases le_or_gt δ 0 with hd|hd
  · let j := J-i
    have ej : J = i+j := by unfold j; ring
    have hw' : 1+2*n < 2*(1+n+δ) := by linarith [mul_lt_mul_of_pos_left hw hp]
    rw [ej] at ea
    obtain ⟨t,ht,h1,h2,_⟩ := minus_coordinates i j n δ a ea hd hw'
    have H0 := scaled (4*(1+t)) (by positivity)
    rw [ej,h1,h2] at H0
    exact realize_minus goal i j a t hi (sub_nonneg.mpr hij) ha ht H0
  · rw [one_pow] at hl hu
    have ht := plus_range i J n δ a F hn hd.le (hi.trans hij) ea hl (by linarith)
    let j := J-δ
    have ej : J = j+δ := by unfold j; ring
    rw [ej] at ea
    obtain ⟨h1,h2,_,_⟩ := plus_coordinates i j n δ a ea
    have H0 := scaled (1+2*δ) (by positivity)
    rw [ej,h1,h2] at H0
    exact realize_plus goal i j a δ hi (sub_nonneg.mpr ht) ha hd.le H0
end Weber
#print axioms Weber.all_scales
