module

public import WeberPhysical
public import WeberNumerator
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Weber
open Finset
abbrev Four := Fin 4
abbrev Perm4 := Equiv.Perm Four

def pair0 : Perm4 :=
  let f : Four → Four := ![1,0,3,2]
  ⟨f,f,by decide,by decide⟩
theorem inv0 : ∀ i, pair0 (pair0 i) = i := by decide
def pair1 : Perm4 :=
  let f : Four → Four := ![2,3,0,1]
  ⟨f,f,by decide,by decide⟩
theorem inv1 : ∀ i, pair1 (pair1 i) = i := by decide
def pair2 : Perm4 :=
  let f : Four → Four := ![3,2,1,0]
  ⟨f,f,by decide,by decide⟩
theorem inv2 : ∀ i, pair2 (pair2 i) = i := by decide

structure Frame where
  d : Four → ℝ
  β : Four → ℝ
  C : ℝ
  E : ℝ
  K : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  hd : ∀ i, 0 < d i
  ord : Monotone d
  hb : ∀ i, 0 ≤ β i
  half : ∀ i, β i ≤ 1/2
  mass : ∑ i, β i = 1
  moment : ∑ i, β i*d i^2 = E
  mean : K = (∑ i, d i^2)/4
  small : d 0^2 ≤ E
  large : E ≤ K
  hc : 0 ≤ C
  total : a+b+c = -(E-C)
  kernel : ∀ i, a*β (pair0 i)+b*β (pair1 i)+c*β (pair2 i) = -(d i^2-C)*β i
  caps : ∀ i, (0 ≤ d i*d (pair0 i)-C ∧ a ≤ d i*d (pair0 i)-C) ∧
    (0 ≤ d i*d (pair1 i)-C ∧ b ≤ d i*d (pair1 i)-C) ∧
    (0 ≤ d i*d (pair2 i)-C ∧ c ≤ d i*d (pair2 i)-C)
  unique : (0 < a → b ≤ 0 ∧ c ≤ 0) ∧ (0 < b → c ≤ 0)

namespace Frame
variable (s : Frame)
noncomputable def D := s.d 0*s.d 1*s.d 2*s.d 3
noncomputable def cost :=
  s.a*(s.d 0*s.d 1+s.d 2*s.d 3)+s.b*(s.d 0*s.d 2+s.d 1*s.d 3)+
  s.c*(s.d 0*s.d 3+s.d 1*s.d 2)
noncomputable def M := ∑ i, s.β i*s.d i
def Ratio (V : ℝ) := ∑ i, s.β i/s.d i ≤ s.M*V
noncomputable def chordV :=
  (s.d 0*s.d 0+s.d 0*s.d 3+s.d 3*s.d 3-s.E)/(s.d 0*s.d 3*(s.E+s.d 0*s.d 3))
noncomputable def sharpV := (1-(s.E-((s.d 0)^2+(s.d 1)^2)/2)/(2*(s.d 3)^2))/(s.d 0*s.d 1)

theorem Mpos : 0 < s.M := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (s.ord (show 0 ≤ i from Fin.zero_le i)) (s.hb i))
  rw [← sum_mul, s.mass,one_mul] at h
  exact (s.hd 0).trans_le h

theorem chord_ok : s.Ratio s.chordV := by
  have h := ratio_chord s.d s.β (s.d 0) (s.d 3) s.E (s.hd 0)
    ((pow_pos (s.hd 0) 2).trans_le s.small)
    (fun i => ⟨s.ord (Fin.zero_le i),s.ord (Fin.le_last i)⟩) s.hb s.mass s.moment
  simp only [sq] at h
  exact h

theorem sharp_ok : s.Ratio s.sharpV ∧ s.Ratio (1/(s.d 0*s.d 1)) := by
  exact ratio_sharp s.d s.β 0 (s.d 0) (s.d 1) (s.d 3) s.E s.M (s.hd 0)
    (s.ord (by decide)) (s.ord (by decide)) rfl (fun i hi => s.ord (by fin_cases i <;> first | decide | exact (hi rfl).elim))
    (fun i => s.ord (Fin.le_last i)) s.hb s.mass (s.half 0) rfl s.moment

theorem edge (x y D : ℝ) (hx : 0 < x) (hy : 0 < y) (he : x*y = D) :
    x+D/x = x+y ∧ y+D/y = x+y := by
  rw [← he, mul_div_cancel_left₀ _ hx.ne',mul_div_cancel_right₀ _ hy.ne',add_comm y]
  exact ⟨rfl,rfl⟩

noncomputable def fee (π : Perm4) (i : Four) := s.d i*s.d (π i)+s.D/(s.d i*s.d (π i))

theorem fee0 (i : Four) :
    s.fee pair0 i = s.d 0*s.d 1+s.d 2*s.d 3 := by
  have h := edge _ _ s.D (mul_pos (s.hd 0) (s.hd 1)) (mul_pos (s.hd 2) (s.hd 3))
    (by unfold D; ring)
  fin_cases i
  · change s.d 0*s.d 1 + s.D/(s.d 0*s.d 1) = _
    exact h.1
  · change s.d 1*s.d 0 + s.D/(s.d 1*s.d 0) = _
    rw [mul_comm (s.d 1)] ; exact h.1
  · change s.d 2*s.d 3 + s.D/(s.d 2*s.d 3) = _
    exact h.2
  · change s.d 3*s.d 2 + s.D/(s.d 3*s.d 2) = _
    rw [mul_comm (s.d 3)] ; exact h.2

theorem fee1 (i : Four) :
    s.fee pair1 i = s.d 0*s.d 2+s.d 1*s.d 3 := by
  have h := edge _ _ s.D (mul_pos (s.hd 0) (s.hd 2)) (mul_pos (s.hd 1) (s.hd 3))
    (by unfold D; ring)
  fin_cases i
  · change s.d 0*s.d 2 + s.D/(s.d 0*s.d 2) = _
    exact h.1
  · change s.d 1*s.d 3 + s.D/(s.d 1*s.d 3) = _
    exact h.2
  · change s.d 2*s.d 0 + s.D/(s.d 2*s.d 0) = _
    rw [mul_comm (s.d 2)] ; exact h.1
  · change s.d 3*s.d 1 + s.D/(s.d 3*s.d 1) = _
    rw [mul_comm (s.d 3)] ; exact h.2

theorem fee2 (i : Four) :
    s.fee pair2 i = s.d 0*s.d 3+s.d 1*s.d 2 := by
  have h := edge _ _ s.D (mul_pos (s.hd 0) (s.hd 3)) (mul_pos (s.hd 1) (s.hd 2))
    (by unfold D; ring)
  fin_cases i
  · change s.d 0*s.d 3 + s.D/(s.d 0*s.d 3) = _
    exact h.1
  · change s.d 1*s.d 2 + s.D/(s.d 1*s.d 2) = _
    exact h.2
  · change s.d 2*s.d 1 + s.D/(s.d 2*s.d 1) = _
    rw [mul_comm (s.d 2)] ; exact h.2
  · change s.d 3*s.d 0 + s.D/(s.d 3*s.d 0) = _
    rw [mul_comm (s.d 3)] ; exact h.1

theorem fees (i : Four) : s.cost = s.a*s.fee pair0 i + s.b*s.fee pair1 i + s.c*s.fee pair2 i := by
  rw [fee0,fee1,fee2]; rfl

theorem basic (π σ τ : Perm4) (a b c p q V J : ℝ)
    (hπ : ∀ i, π (π i) = i) (hσ : ∀ i, σ (σ i) = i) (hτ : ∀ i, τ (τ i) = i)
    (hp : 0 < p) (hq : 0 < q) (hD : p*q = s.D)
    (hpq : ∀ i, s.d i*s.d (π i) = p ∨ s.d i*s.d (π i) = q)
    (caps : (0 ≤ p-s.C ∧ a ≤ p-s.C) ∧ (0 ≤ q-s.C ∧ a ≤ q-s.C))
    (hk : ∀ i, a*s.β (π i)+b*s.β (σ i)+c*s.β (τ i) = -(s.d i^2-s.C)*s.β i)
    (hcost : ∀ i, s.cost = a*s.fee π i+b*s.fee σ i+c*s.fee τ i)
    (ht : a+b+c = -(s.E-s.C)) (hb : b ≤ 0) (hc : c ≤ 0) (hv : s.Ratio V)
    (hh : 0 ≤ Pack.harm p q s.E s.C J V) : s.cost ≤ J := by
  apply sub_nonneg.mp
  apply le_trans hh
  apply harmonic_reduction s.d s.β π σ τ a b c s.C V s.M s.E J s.cost p q
    (min (p-s.C) (q-s.C)) hπ hσ hτ s.hd s.hb s.Mpos rfl s.hc hv hk hp hq
    (le_min caps.1.1 caps.2.1) (min_le_left _ _) (min_le_right _ _)
    (le_min caps.1.2 caps.2.2) hb hc ht hpq
  intro i
  rw [hD]
  exact hcost i

theorem edges0 (i : Four) :
    s.d i*s.d (pair0 i) = (s.d 0*s.d 1) ∨ s.d i*s.d (pair0 i) = (s.d 2*s.d 3) := by
  fin_cases i
  · left; rfl
  · left; exact mul_comm _ _
  · right; rfl
  · right; exact mul_comm _ _

theorem basic0 (J V : ℝ) (hb : s.b ≤ 0) (hc : s.c ≤ 0) (hv : s.Ratio V)
    (hh : 0 ≤ Pack.harm (s.d 0*s.d 1) (s.d 2*s.d 3) s.E s.C J V) : s.cost ≤ J := by
  refine s.basic pair0 pair1 pair2 s.a s.b s.c _ _ _ _ inv0 inv1 inv2
    (mul_pos (s.hd 0) (s.hd 1)) (mul_pos (s.hd 2) (s.hd 3)) (by unfold D;ring)
    s.edges0 ⟨(s.caps 0).1,(s.caps 2).1⟩ ?_ ?_ ?_ hb hc hv hh
  · intro i; rw [← s.kernel i]
  · intro i; rw [s.fees i]
  · rw [← s.total]

theorem edges1 (i : Four) :
    s.d i*s.d (pair1 i) = (s.d 0*s.d 2) ∨ s.d i*s.d (pair1 i) = (s.d 1*s.d 3) := by
  fin_cases i
  · left; rfl
  · right; rfl
  · left; exact mul_comm _ _
  · right; exact mul_comm _ _

theorem basic1 (J V : ℝ) (hb : s.a ≤ 0) (hc : s.c ≤ 0) (hv : s.Ratio V)
    (hh : 0 ≤ Pack.harm (s.d 0*s.d 2) (s.d 1*s.d 3) s.E s.C J V) : s.cost ≤ J := by
  refine s.basic pair1 pair0 pair2 s.b s.a s.c _ _ _ _ inv1 inv0 inv2
    (mul_pos (s.hd 0) (s.hd 2)) (mul_pos (s.hd 1) (s.hd 3)) (by unfold D;ring)
    s.edges1 ⟨(s.caps 0).2.1,(s.caps 1).2.1⟩ ?_ ?_ ?_ hb hc hv hh
  · intro i; rw [← s.kernel i]; ring
  · intro i; rw [s.fees i]; ring
  · rw [← s.total]; ring

theorem edges2 (i : Four) :
    s.d i*s.d (pair2 i) = (s.d 1*s.d 2) ∨ s.d i*s.d (pair2 i) = (s.d 0*s.d 3) := by
  fin_cases i
  · right; rfl
  · left; rfl
  · left; exact mul_comm _ _
  · right; exact mul_comm _ _

theorem basic2 (J V : ℝ) (hb : s.a ≤ 0) (hc : s.b ≤ 0) (hv : s.Ratio V)
    (hh : 0 ≤ Pack.harm (s.d 1*s.d 2) (s.d 0*s.d 3) s.E s.C J V) : s.cost ≤ J := by
  refine s.basic pair2 pair0 pair1 s.c s.a s.b _ _ _ _ inv2 inv0 inv1
    (mul_pos (s.hd 1) (s.hd 2)) (mul_pos (s.hd 0) (s.hd 3)) (by unfold D;ring)
    s.edges2 ⟨(s.caps 1).2.2,(s.caps 0).2.2⟩ ?_ ?_ ?_ hb hc hv hh
  · intro i; rw [← s.kernel i]; ring
  · intro i; rw [s.fees i]; ring
  · rw [← s.total]; ring

theorem choose (J V : ℝ) (hv : s.Ratio V)
    (hxy : 0 < s.a → s.cost ≤ J)
    (hxz : 0 ≤ Pack.harm (s.d 0*s.d 2) (s.d 1*s.d 3) s.E s.C J V)
    (hyz : 0 ≤ Pack.harm (s.d 1*s.d 2) (s.d 0*s.d 3) s.E s.C J V) :
    s.cost ≤ J := by
  rcases lt_or_ge 0 s.a with h|h
  · exact hxy h
  rcases le_or_gt s.c 0 with hc|hc
  · exact s.basic1 J V h hc hv hxz
  · exact s.basic2 J V h (le_of_not_gt fun hb => (not_lt.mpr (s.unique.2 hb)) hc) hv hyz

end Frame
end Weber
#print axioms Weber.Frame.choose
namespace Weber.Frame
open Finset
variable (s : Frame)

noncomputable def wt (i : Four) := s.β i*s.d i/s.M
noncomputable def edge0 (i : Four) := s.d i*s.d (pair0 i)
theorem wt_sum : ∑ i, s.wt i = 1 := by
  simp only [wt,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ s.Mpos.ne'

theorem end_average :
    let p := s.d 0*s.d 1
    let q := s.d 2*s.d 3
    0 ≤ ∑ i, s.wt i*(s.E^2+p*q*(1-2*s.E/s.K)-p*penalty s.E (s.edge0 i)) := by
  intro p q
  have h := endpoint_physical _ _ _ _ s.K s.E (s.β 0) (s.β 1) (s.β 2) (s.β 3)
    (s.hd 0) (s.ord (show (0 : Four) ≤ 1 by decide))
    (s.ord (show (1 : Four) ≤ 2 by decide)) (s.ord (show (2 : Four) ≤ 3 by decide))
    (by rw [s.mean, Fin.sum_univ_four]) s.large s.small
    (s.hb 0) (s.hb 1) (s.hb 2) (s.hb 3)
    (by simpa only [Fin.sum_univ_four] using s.mass)
    (by simpa only [Fin.sum_univ_four] using s.moment)
  rw [Fin.sum_univ_four, show s.edge0 0 = p from rfl,show s.edge0 1 = p from mul_comm _ _,
      show s.edge0 2 = q from rfl,show s.edge0 3 = q from mul_comm _ _]
  convert div_nonneg h s.Mpos.le using 1
  unfold wt p q
  ring

theorem alternative (J F V : ℝ) (ha : 0 < s.a) (hv : s.Ratio V)
    (h : let p := s.d 0*s.d 1
         let q := s.d 2*s.d 3
         s.E^2 < p*q ∧ F^2 ≤ p*q ∧
         0 ≤ J+2*(s.E-s.C)*F+(p*q-F^2)*(1-s.C*V)-(p-s.C)*penalty F p-
           (1-s.C/p)*(p*q-F^2)/(p*q-s.E^2)*(s.E^2+p*q*(1-2*s.E/s.K)-p*penalty s.E p)) :
    s.cost ≤ J := by
  let p := s.d 0*s.d 1
  let q := s.d 2*s.d 3
  have hp : 0 < p := mul_pos (s.hd 0) (s.hd 1)
  have hq : 0 < q := mul_pos (s.hd 2) (s.hd 3)
  obtain ⟨hd,hf,hh⟩ := h
  have hbc := s.unique.1 ha
  have hw (i : Four) : 0 ≤ s.wt i := div_nonneg (mul_nonneg (s.hb i) (s.hd i).le) s.Mpos.le
  have H := kernel_average s.d s.β pair0 pair1 pair2 s.a s.b s.c s.C V s.M
    inv0 inv1 inv2 s.hd s.Mpos rfl s.hc hv s.kernel
  apply sub_nonneg.mp
  apply le_trans hh
  refine comparison_reduction s.wt s.edge0 p q s.C s.E F s.K J V s.cost hp hq
    (sub_nonneg.mp (s.caps 0).1.1) hd hf s.wt_sum s.edges0 ?_ s.end_average
  refine averaged_margin s.wt s.edge0 (fun i => s.d i*s.d (pair1 i))
    (fun i => s.d i*s.d (pair2 i)) (p*q) F s.E s.C V (p-s.C) J s.cost s.a s.b s.c
    hw s.wt_sum (fun i => mul_pos (s.hd i) (s.hd _))
    (fun i => mul_pos (s.hd i) (s.hd _)) (fun i => mul_pos (s.hd i) (s.hd _))
    (s.caps 0).1.2 hbc.1 hbc.2 s.total hf ?_ H
  intro i
  rw [show p*q=s.D by unfold D p q; ring]
  exact s.fees i
end Weber.Frame
#print axioms Weber.Frame.alternative
