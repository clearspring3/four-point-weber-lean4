module

public import WeberModel
public import WeberSharpCase

@[expose] public section

namespace Weber.Pack
set_option maxHeartbeats 5000000
theorem homog_simple (x y z w h A p q b F : ℝ) :
    simpleTarget x y z w h A p q b (b*F) = b^2*simpleTarget x y z w h A p q 1 F := by
  unfold simpleTarget
  dsimp
  generalize x*y*(z+w)+z*w*(x+y) = Z
  generalize x*y+z*w+(x+y)*(z+w) = S
  generalize x+y+z+w = T
  generalize x*y = V
  generalize p*q = D
  generalize p+q = M
  generalize (p-q)^2 = I
  ring
theorem homog_sharp (x y z w h A p q lo b F : ℝ) :
    sharpTarget x y z w h A p q lo b (b*F) = b^3*sharpTarget x y z w h A p q lo 1 F := by
  unfold sharpTarget
  dsimp
  generalize x*y*(z+w)+z*w*(x+y) = Z
  generalize x*y+z*w+(x+y)*(z+w) = S
  generalize x+y+z+w = T
  generalize x*y = V
  generalize p*q = D
  generalize p+q = M
  generalize (p-q)^2 = I
  ring

def ValidII (x y z w h A lo F : ℝ) (cut : Prop) : Prop :=
  0 ≤ simpleTarget x y z w h A (x*z) (y*w) 1 F ∧
  0 ≤ simpleTarget x y z w h A (y*z) (x*w) 1 F ∧
  (cut → 0 ≤ sharpTarget x y z w h A (x*y) (z*w) lo 1 F)

theorem second_closed (i j a t F : ℝ) (hi0 : 0 ≤ i) (hj0 : 0 ≤ j)
    (ha0 : 0 ≤ a) (ht0 : 0 ≤ t)
    (hs : 0 ≤ -2*i^2*t-2*i*t+j^2+2*j*t+j-2*a*t+2*t^2)
    (ho : 0 ≤ 1+2*(a+i+i*i+j*(1+j+2*t))-(1+2*t)*(1+2*(j+t)))
    (hd : 0 ≤ j+t-i) (hk : 0 ≤ j+j^2-2*t^2) (cut : Prop) :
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
  lo ≤ F → F ≤ hi →
  (cut → ∀ r : ℝ, 0 ≤ r → F-lo=r*(hi-F) →
    (x^2+A)*(z^2-y^2-2*(F-lo)) ≤ r*(h^2-F)*(F-A-x^2)) →
  ValidII x y z w h A lo F cut := by
  intro J B x y z w h A lo hi hl hu hg
  rcases hu.eq_or_lt with he|he
  · rw [he]
    exact ⟨coeffXZ2 i j a t hi0 hj0 ha0 ht0 hs ho hd hk,
      coeffYZ2 i j a t hi0 hj0 ha0 ht0 hs ho hd hk,fun _ =>
        nonneg_of_mul_nonneg_right (coeffP2XY2 i j a t hi0 hj0 ha0 ht0 hs ho hd hk)
          (by norm_num)⟩
  obtain ⟨r,hr,hf,hgap⟩ := interpolation_parameter lo hi F hl he
  obtain ⟨h1,h2⟩ := second_two i j a t r hi0 hj0 ha0 ht0 hr hs ho hd hk
  have aux (p q : ℝ) (h0 : 0 ≤ simpleTarget x y z w h A p q (1+r) (lo+r*hi)) :
      0 ≤ simpleTarget x y z w h A p q 1 F := by
    rw [hf,homog_simple] at h0
    exact nonneg_of_mul_nonneg_right h0 (by positivity)
  refine ⟨aux _ _ h1,aux _ _ h2,?_⟩
  intro hh
  have hc := cut_clear x y z h A (F-A) F (h^2-F) lo hi r (1+r) rfl hf rfl rfl (hg hh r hr hgap)
  have H : 0 ≤ sharpTarget x y z w h A (x*y) (z*w) lo (1+r) (lo+r*hi) :=
    sharp_case i j a t r hr hi0 hj0 ha0 ht0 hs ho hd hk hc
  rw [hf,homog_sharp] at H
  exact nonneg_of_mul_nonneg_right H (by positivity)
end Weber.Pack
#print axioms Weber.Pack.second_closed

namespace Weber.Frame
open Pack Finset
variable (s : Frame)
noncomputable def low (A : ℝ) := A+((s.d 0)^2+(s.d 1)^2)/2
noncomputable def upper (h A : ℝ) := 2*s.d 0*h-(s.d 0)^2-A

theorem cut_from_rows (h A L F J : ℝ) (sc : s.Scaled h A L F J)
    (hu : F ≤ s.upper h A) (ha : 0 < s.a) (r : ℝ) (hr : 0 ≤ r)
    (hi : F-s.low A=r*(s.upper h A-F)) :
    (s.d 0^2+A)*(s.d 2^2-s.d 1^2-2*(F-s.low A)) ≤ r*(h^2-F)*(F-A-s.d 0^2) := by
  have hx (i j : Four) (hij : i ≤ j) := pow_le_pow_left₀ (s.hd i).le (s.ord hij) 2
  rw [← sc.hL,← sc.he]
  refine geometric_constraint (s.d 0) (s.d 1) (s.d 2) (s.d 3) h s.E F A L s.C
    s.a s.b s.c (s.β 0) (s.β 1) (s.β 2) (s.β 3) r (hx _ _ (by decide))
    (hx _ _ (by decide)) (hx _ _ (by decide)) (s.half 0) (s.hb 1) (s.hb 2) (s.hb 3)
    (by simpa only [Fin.sum_univ_four] using s.mass)
    (by simpa only [Fin.sum_univ_four] using s.moment)
    ?_ ?_ s.total ha sc.ha.le (by linarith [sc.he]) sc.hL sc.hl sc.hc hr hu hi
  · have h0 : s.a*s.β 1+s.b*s.β 2+s.c*s.β 3 = -(s.d 0^2-s.C)*s.β 0 := s.kernel 0
    linarith
  · have h1 : s.a*s.β 0+s.b*s.β 3+s.c*s.β 2 = -(s.d 1^2-s.C)*s.β 1 := s.kernel 1
    linarith

theorem caseII (h A L F J : ℝ) (sc : s.Scaled h A L F J)
    (v : ValidII (s.d 0) (s.d 1) (s.d 2) (s.d 3) h A (s.low A) F (0 < s.a)) :
    s.cost ≤ J := by
  obtain ⟨h1,h2,h0⟩ := v
  have harm (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hD : p*q=s.D)
      (H : 0 ≤ simpleTarget (s.d 0) (s.d 1) (s.d 2) (s.d 3) h A p q 1 F) :
      0 ≤ Pack.harm p q s.E s.C J (1/(s.d 0*s.d 1)) :=
    simple_to_scalar _ _ _ _ h A p q 1 F s.E L s.C J hp hq (s.hd 0) (s.hd 1)
      sc.hh sc.hl one_pos sc.he sc.hL sc.hc (sc.hj _ _ hD) (by rw [one_mul]; exact H)
  refine s.choose J _ s.sharp_ok.2 ?_
    (harm _ _ (mul_pos (s.hd 0) (s.hd 2)) (mul_pos (s.hd 1) (s.hd 3)) (by unfold D; ring) h1)
    (harm _ _ (mul_pos (s.hd 1) (s.hd 2)) (mul_pos (s.hd 0) (s.hd 3)) (by unfold D; ring) h2)
  intro ha
  apply s.basic0 J s.sharpV (s.unique.1 ha).1 (s.unique.1 ha).2 s.sharp_ok.1
  unfold sharpV
  rw [show s.E-((s.d 0)^2+(s.d 1)^2)/2 = F-s.low A by unfold low; rw [sc.he]; ring]
  exact sharp_to_scalar _ _ _ _ h A _ _ 1 F s.E L s.C J (s.low A)
    (mul_pos (s.hd 0) (s.hd 1)) (mul_pos (s.hd 2) (s.hd 3)) (s.hd 0) (s.hd 1) (s.hd 3)
    sc.hh sc.hl one_pos sc.he sc.hL sc.hc (sc.hj _ _ (by unfold D; ring)) (by rw [one_mul]; exact h0 ha)
end Weber.Frame
#print axioms Weber.Frame.caseII
