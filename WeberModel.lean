module

public import WeberLimit

@[expose] public section

namespace Weber.Pack
theorem alternative_weak (x y z w h A p q lo hi r b F E L C K J : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hh : 0 < h) (hl : 0 < L) (ha : 0 < A)
    (hb : 0 < b) (he : E = F-A) (hL : L = h^2-F) (hc : L*C = A*F)
    (hk : K = h*h-A) (hK : 0 < K) (hE : 0 < E)
    (hr : 1+r=b) (hf : lo+r*hi=b*F)
    (hv : 0 < x*w*(b*E+b*x*w))
    (hj : numerator x y z w h A b (b*F) p q = 2*h^2*L*J*b^2)
    (hgap : (p+q)*(lo+r*hi)-2*(p*q)*(1+r) ≤ 0)
    (hpoly : 0 ≤ comparisonPoly x y z w h A lo hi p q r) :
    let V := (x*x+x*w+w*w-E)/(x*w*(E+x*w))
    E^2 < p*q ∧ F^2 ≤ p*q ∧
    0 ≤ J+2*(E-C)*F+(p*q-F^2)*(1-C*V)-(p-C)*penalty F p-
      (1-C/p)*(p*q-F^2)/(p*q-E^2)*(E^2+p*q*(1-2*E/K)-p*penalty E p) := by
  intro V
  have hF : 0 < F := by linarith
  rw [hf,hr] at hgap
  have hf' : (p+q)*F ≤ 2*(p*q) := by
    apply le_of_mul_le_mul_right _ hb
    linarith
  have hD : F^2 ≤ p*q := by
    have h1 := mul_self_le_mul_self (show 0 ≤ (p+q)*F by positivity) hf'
    have h2 := mul_nonneg (sq_nonneg (p-q)) (sq_nonneg F)
    apply le_of_mul_le_mul_left _ (show 0 < 4*p*q by positivity)
    nlinarith only [h1,h2]
  have hd : E^2 < p*q := lt_of_lt_of_le (by nlinarith : E^2 < F^2) hD
  refine ⟨hd,hD,?_⟩
  let U := b*(x*x+x*w+w*w)-b*E
  let D := x*w*(b*E+b*x*w)
  have hV : U/D=V := by
    unfold U D V
    rw [← mul_sub,show x*w*(b*E+b*x*w)=b*(x*w*(E+x*w)) by ring, mul_div_mul_left _ _ hb.ne']
  change 0 ≤ rawAlt h A (1+r) (lo+r*hi) (x+y+z+w) (x*y*(z+w)+z*w*(x+y))
    (x*y+z*w+(x+y)*(z+w)) p q
    ((1+r)*(x*x+x*w+w*w)-((lo+r*hi)-(1+r)*A)) (x*w*((lo+r*hi)-(1+r)*A+(1+r)*x*w)) at hpoly
  rw [hr,hf,show b*F-b*A=b*E by rw [he]; ring] at hpoly
  have H := mul_nonneg ha.le hpoly
  unfold numerator at hj
  rw [alt_expand, hj, ← hk,show b*F-b*A=b*E by rw [he]; ring,
    show b*h*h-b*F=b*L by rw [hL]; ring,
    alt_scale _ _ _ _ _ _ _ _ _ _ _ _ _ hp hK hv hd hc, hV] at H
  exact nonneg_of_mul_nonneg_right H (by have := sub_pos.mpr hd; positivity)
end Weber.Pack

namespace Weber.Frame
open Pack
variable (s : Frame)
structure Scaled (h A L F J : ℝ) : Prop where
  hh : 0 < h
  ha : 0 < A
  hl : 0 < L
  he : s.E = F-A
  hL : L = h^2-F
  hc : L*s.C = A*F
  hk : s.K = h*h-A
  hj : ∀ p q : ℝ, p*q = s.D →
    numerator (s.d 0) (s.d 1) (s.d 2) (s.d 3) h A 1 (1*F) p q = 2*h^2*L*J*1^2

theorem caseI (h A L F J : ℝ) (sc : s.Scaled h A L F J)
    (v : ValidI (s.d 0) (s.d 1) (s.d 2) (s.d 3) h A F) :
    s.cost ≤ J := by
  have hE := (pow_pos (s.hd 0) 2).trans_le s.small
  have harm (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hD : p*q=s.D)
      (H : 0 ≤ harmonicPoly (s.d 0) (s.d 1) (s.d 2) (s.d 3) h A F 0 p q 0) :
      0 ≤ Pack.harm p q s.E s.C J s.chordV :=
    chord_to_scalar _ _ _ _ h A p q 1 F s.E L s.C J F 0 0 hp hq (s.hd 0) (s.hd 3)
      sc.hh sc.hl one_pos sc.he hE sc.hL sc.hc (sc.hj _ _ hD) (by norm_num) (by ring) H
  obtain ⟨h1,h2,h0⟩ := v
  refine s.choose J s.chordV s.chord_ok ?_
    (harm _ _ (mul_pos (s.hd 0) (s.hd 2)) (mul_pos (s.hd 1) (s.hd 3)) (by unfold D; ring) h1)
    (harm _ _ (mul_pos (s.hd 1) (s.hd 2)) (mul_pos (s.hd 0) (s.hd 3)) (by unfold D; ring) h2)
  intro ha
  have hp := mul_pos (s.hd 0) (s.hd 1)
  have hq := mul_pos (s.hd 2) (s.hd 3)
  have hD : s.d 0*s.d 1*(s.d 2*s.d 3) = s.D := by unfold D; ring
  rcases h0 with h0|⟨hg,h0⟩
  · exact s.basic0 J s.chordV (s.unique.1 ha).1 (s.unique.1 ha).2 s.chord_ok (harm _ _ hp hq hD h0)
  refine s.alternative J F s.chordV ha s.chord_ok ?_
  have hx := s.hd 0
  have hw := s.hd 3
  exact alternative_weak _ _ _ _ h A _ _ F 0 0 1 F s.E L s.C s.K J
    hp hq sc.hh sc.hl sc.ha one_pos sc.he sc.hL sc.hc sc.hk (hE.trans_le s.large)
    hE (by norm_num) (by ring) (by positivity) (sc.hj _ _ hD) (by linarith) h0
end Weber.Frame
#print axioms Weber.Frame.caseI
