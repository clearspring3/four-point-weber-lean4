module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Weber
noncomputable def penalty (F B : ℝ) := (B-F)^2/B

theorem product_identity (D F B : ℝ) (hb : 0 < B) :
    B + D/B = 2*F + (D-F^2)/B + penalty F B := by
  unfold penalty
  field_simp
  ring

theorem row_bound (D F B G R a b c U : ℝ)
    (hB : 0 < B) (hG : 0 < G) (hR : 0 < R)
    (ha : a ≤ U) (hb : b ≤ 0) (hc : c ≤ 0) :
    a*(B+D/B)+b*(G+D/G)+c*(R+D/R) ≤
    2*F*(a+b+c)+(D-F^2)*(a/B+b/G+c/R)+U*penalty F B := by
  rw [product_identity D F B hB, product_identity D F G hG,
      product_identity D F R hR]
  have hp (x : ℝ) (hx : 0 < x) : 0 ≤ penalty F x :=
    div_nonneg (sq_nonneg _) hx.le
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right ha (hp B hB),
    mul_nonpos_of_nonpos_of_nonneg hb (hp G hG),
    mul_nonpos_of_nonpos_of_nonneg hc (hp R hR)]

theorem pair_reduction {ι : Type} [Fintype ι] (b f w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hmean : ∑ i, w i * b i = 0)
    (hn : ∃ i, b i < 0)
    (hz : ∀ i, b i = 0 → 0 ≤ f i)
    (hp : ∀ i j, b i < 0 → 0 < b j → 0 ≤ f i * b j - f j * b i) :
    0 ≤ ∑ i, w i * f i := by
  classical
  let s := Finset.univ.filter (fun i => b i < 0)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hn
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun j => f j / b j) hs
  have hi' := (Finset.mem_filter.mp hi).2
  have h (j : ι) : f i / b i * b j ≤ f j := by
    rcases lt_trichotomy (b j) 0 with hj | hj | hj
    · exact (div_le_iff_of_neg hj).mp (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
    · rw [hj, mul_zero]
      exact hz j hj
    · rw [div_mul_eq_mul_div, div_le_iff_of_neg hi']
      linarith only [hp i j hi' hj]
  calc
    0 = f i / b i * ∑ j, w j * b j := by rw [hmean, mul_zero]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (h j) (hw j)

theorem endpoint_small (x z y w K a : ℝ)
    (hK : K = (x^2 + z^2 + y^2 + w^2)/4)
    (ha : a = (y*w-x*z)/2) (h : 0 ≤ a) :
    2*(K-1)*(1-x^2) ≤ 2*K-x*z-y*w + 2*a*(K-1) := by
  have id : 2*(2*K-x*z-y*w + 2*a*(K-1) - 2*(K-1)*(1-x^2)) =
      (x*(x+z)-2)^2 + 4*a*(K-2+x^2) + (x*(y-w))^2 := by
    rw [hK, ha]
    ring
  by_cases h1 : 0 ≤ K-2+x^2
  · linarith only [id, sq_nonneg (x*(x+z)-2), mul_nonneg h h1, sq_nonneg (x*(y-w))]
  have id2 : 2*(2*K-x*z-y*w + 2*a*(K-1) - 2*(K-1)*(1-x^2)) =
      (2*(K-1)-x*(z-x))^2 + (2-K-x^2)*(z-x)^2 + (2-K)*(y-w)^2 := by
    rw [hK, ha]
    ring
  have h2 : 0 ≤ 2-K-x^2 := by linarith
  have h3 : 0 ≤ 2-K := by linarith [sq_nonneg x]
  linarith only [id2, sq_nonneg (2*(K-1)-x*(z-x)),
    mul_nonneg h2 (sq_nonneg (z-x)), mul_nonneg h3 (sq_nonneg (y-w))]

theorem endpoint_large (x z y w K p q : ℝ)
    (hK : K = (x^2 + z^2 + y^2 + w^2)/4)
    (hp : p = x*z) (hq : q = y*w)
    (h : p ≤ q) (hpos : 0 < p) :
    2*(K-1)*(1-y^2) ≤ 2*(K-q) + (q-p)*K/(p*q) := by
  have hqpos := lt_of_lt_of_le hpos h
  let R := y^2+q-2
  have id : 2*(2*(K-q) + (q-p)*K/(p*q) - 2*(K-1)*(1-y^2)) =
      (p*R-(q-p))^2/(p*q) + (q-p)*(R^2+(y^2-q)^2)/(2*q)
      + (q-p)*((x-z)^2+(y-w)^2)/(2*p*q) + (y*(x-z))^2 := by
    unfold R
    field_simp
    rw [hK, hp, hq]
    ring
  have hh := sub_nonneg.mpr h
  have hn : 0 ≤ (p*R-(q-p))^2/(p*q) + (q-p)*(R^2+(y^2-q)^2)/(2*q)
      + (q-p)*((x-z)^2+(y-w)^2)/(2*p*q) + (y*(x-z))^2 := by positivity
  linarith only [id, hn]

theorem cancel_pair (P Q E F C : ℝ) (hp : 0 < P) (hq : 0 < Q)
    (hd : E^2 < P*Q) :
    (P-C)*(penalty F P - penalty F Q) =
      ((1-C/P)*(P*Q-F^2)/(P*Q-E^2))*P*(penalty E P - penalty E Q) := by
  have h := sub_pos.mpr hd
  unfold penalty
  field_simp
  ring

theorem chord (l u d E : ℝ) (hl : 0 < l) (he : 0 < E)
    (h1 : l ≤ d) (h2 : d ≤ u) :
    1/d - (l^2+l*u+u^2-E)/(l*u*(E+l*u))*d ≤
      (l+u)/(l*u*(E+l*u))*(E-d^2) := by
  have hd := hl.trans_le h1
  have hu := hd.trans_le h2
  have h0 : 0 < E+l*u := by positivity
  field_simp
  have hn : 0 ≤ (d-l)*(u-d)*(E+l*u+d*(l+u)) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)) (by positivity)
  linarith only [hn]

theorem concave_margin (D R T Z U P Q : ℝ) (hD : D ≤ R)
    (L M s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    let f := fun x : ℝ =>
      (-2*x+2*x*(x-2*U))*D +
      U*(T*Z/2-(1-x)*(T^2-4*(1-U))/2+(1-x+U)*Z-T*D)
      +2*(x*(1-x)-U)*R - (x*P-U*(1-x))*(P+Q-2*R)
    s*f L+(1-s)*f M ≤ f (s*L+(1-s)*M) := by
  dsimp
  have h := mul_nonneg (mul_nonneg hs (sub_nonneg.mpr ht))
    (mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg (L-M)))
  linarith only [h]

theorem worst_pair (P Q D G : ℝ) (hp : 0 < P) (hq : P ≤ Q)
    (hD : D = P*Q) (hg : G^2 ≤ D) :
    penalty G P ≤ penalty G Q := by
  have hq' := hp.trans_le hq
  unfold penalty
  field_simp
  rw [hD] at hg
  linarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hg)]

theorem gain (J D R G E C P Q V Z : ℝ)
    (hq : 0 < Q) (hd : R^2 = D)
    (hz : Z = 1-C*V+(P-C)/Q) (hg : G*Z = E+P-2*C) :
    J+2*(E-C)*G+(D-G^2)*(1-C*V)-(P-C)*penalty G Q =
    J+2*(E-C)*R-(P-C)*penalty R Q+Z*(R-G)^2 := by
  unfold penalty
  rw [← hd, hz]
  rw [hz] at hg
  field_simp at hg ⊢
  linear_combination 2*(R-G)*hg

theorem initial_amgm (E R P Q : ℝ) (hr : 0 ≤ R) (hr1 : R ≤ 1)
    (he : R ≤ E) (hp : 0 ≤ P) (hpR : P ≤ R)
    (hs : P+Q ≤ 2) (hd : P*Q = R^2) :
    0 ≤ 2*E*R*(1-R) - (R-P)^2 := by
  have h0 := sub_nonneg.mpr hr1
  have h1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr he) hr) h0
  rcases le_total P (R^2) with h|h
  · linarith only [hd, h1, mul_nonneg hp (sub_nonneg.mpr hs),
      mul_nonneg (sub_nonneg.mpr h) h0]
  · have h2 : R-P ≤ R*(1-R) := by linarith only [h]
    have h3 := pow_le_pow_left₀ (sub_nonneg.mpr hpR) h2 2
    linarith only [h1, h3, mul_nonneg (mul_nonneg (sq_nonneg R) h0)
      (show 0 ≤ 1+R by linarith)]

theorem initial_cancel (E D P A : ℝ)
    (ha : (P-E)^2 + 2*E*(D-E) ≤ A*(D-E^2)) :
    0 ≤ -2*E*D - P^2 - D + 2*(E+P)*E + (D-E^2)*(1+A) := by
  linarith only [ha]

theorem initial_sqrt (E R P D : ℝ) (hd : R^2 = D)
    (ha : 0 ≤ 2*E*R*(1-R) - (R-P)^2) :
    0 ≤ -2*E*D - P^2 - D + 2*(E+P)*R := by
  rw [← hd]
  linarith only [ha]

end Weber
namespace Weber

theorem kernel_cut (b s e u z : ℝ) (hs : 0 ≤ s) (he : 0 ≤ e) (hz : 0 ≤ z)
    (hr : s ≤ b*(e+2*s)) (hu : b*z ≤ u) :
    s*(z-2*u) ≤ u*e := by
  nlinarith only [mul_le_mul_of_nonneg_right hr hz,
    mul_le_mul_of_nonneg_right hu (show 0 ≤ e+2*s by positivity)]

theorem cut_rescale (s e u z r L X gap : ℝ)
    (he : 0 ≤ e) (hr : 0 ≤ r) (hl : 0 < L) (hx : 0 ≤ X) (hg : 0 < gap)
    (hu : u = r*gap) (hs : X*gap ≤ L*s)
    (hc : s*(z-2*u) ≤ u*e) :
    X*(z-2*u) ≤ r*L*e := by
  by_cases hz : 0 ≤ z-2*u
  · apply le_of_mul_le_mul_left _ hg
    rw [hu] at hc hz ⊢
    nlinarith only [mul_le_mul_of_nonneg_right hs hz, mul_le_mul_of_nonneg_left hc hl.le]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hx (le_of_not_ge hz)) (by positivity)

theorem cut_square (h x A F L C : ℝ) (hl : L = h^2-F) (hc : L*C = A*F) :
    L*(x^2-C) = (x*h-x^2-A)^2+(x^2+A)*(2*x*h-x^2-A-F) := by
  rw [mul_sub, hc, hl]
  ring

theorem combine_certificate (f m c v : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c) (hv : 0 < v)
    (h : 0 ≤ f*v-c*m) : 0 ≤ f := by
  apply nonneg_of_mul_nonneg_left _ hv
  linarith only [h, mul_nonneg hc hm]

end Weber
namespace Weber
open Finset

theorem harmonic_bound (p q C U G D B : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hc : 0 ≤ C)
    (hu0 : 0 ≤ U) (hu : U ≤ p-C) (hv : U ≤ q-C)
    (hg : G = 2*(p*q)/(p+q)) (hd : D = p*q)
    (hb : B = p ∨ B = q) :
    U*penalty G B ≤ (D-G^2)*(1-C/p) := by
  have hm : 0 < p+q := by positivity
  have h : U*B ≤ (p-C)*q := by
    rcases hb with rfl|rfl
    · rcases le_total B q with h|h
      · exact (mul_le_mul_of_nonneg_left h hu0).trans (mul_le_mul_of_nonneg_right hu hq.le)
      · nlinarith [mul_le_mul_of_nonneg_right hv hp.le, mul_nonneg hc (sub_nonneg.mpr h)]
    · exact mul_le_mul_of_nonneg_right hu hq.le
  have he : penalty G B = B*((p-q)^2/(p+q)^2) := by
    rw [hg]
    unfold penalty
    rcases hb with rfl|rfl <;> field_simp <;> ring
  rw [he, ← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right h (show 0 ≤ (p-q)^2/(p+q)^2 by positivity))
  rw [hg,hd]
  apply le_of_eq
  field_simp
  ring

theorem averaged_margin {ι : Type} [Fintype ι]
    (w B H R : ι → ℝ) (D G E C V U J cost a b c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hb : ∀ i, 0 < B i) (hh : ∀ i, 0 < H i) (hr : ∀ i, 0 < R i)
    (ha : a ≤ U) (hb' : b ≤ 0) (hc : c ≤ 0)
    (ht : a+b+c = -(E-C)) (hg : G^2 ≤ D)
    (hcost : ∀ i, cost = a*(B i+D/B i)+b*(H i+D/H i)+c*(R i+D/R i))
    (hk : ∑ i, w i * (a/B i+b/H i+c/R i) ≤ -1+C*V) :
    J+2*(E-C)*G+(D-G^2)*(1-C*V)-U*(∑ i, w i*penalty G (B i)) ≤ J-cost := by
  have hrow (i : ι) :
      w i * cost ≤ w i * (2*G*(-(E-C))) +
        (D-G^2)*(w i*(a/B i+b/H i+c/R i)) + U*(w i*penalty G (B i)) := by
    rw [mul_left_comm (D-G^2), mul_left_comm U, ← mul_add, ← mul_add, ← ht]
    exact mul_le_mul_of_nonneg_left ((hcost i).le.trans (row_bound D G _ _ _ a b c U
      (hb i) (hh i) (hr i) ha hb' hc)) (hw i)
  have h := sum_le_sum (s := univ) (fun i _ => hrow i)
  rw [← sum_mul, hs, sum_add_distrib, sum_add_distrib, ← sum_mul, hs,
    ← mul_sum, ← mul_sum] at h
  linarith only [h,mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hg)]

theorem kernel_transfer {ι : Type} [Fintype ι] (d β : ι → ℝ) (π : Equiv.Perm ι)
    (hπ : ∀ i, π (π i) = i) (hd : ∀ i, 0 < d i) (a : ℝ) :
    ∑ i, (β i * d i)*(a/(d i*d (π i))) = ∑ i, a*β (π i)/d i := by
  rw [← Equiv.sum_comp π (fun i => a*β (π i)/d i)]
  apply sum_congr rfl
  intro i _
  rw [hπ]
  have h := hd i
  have k := hd (π i)
  field_simp

theorem kernel_average {ι : Type} [Fintype ι] (d β : ι → ℝ)
    (π σ τ : Equiv.Perm ι) (a b c C V M : ℝ)
    (hπ : ∀ i, π (π i) = i) (hσ : ∀ i, σ (σ i) = i) (hτ : ∀ i, τ (τ i) = i)
    (hd : ∀ i, 0 < d i) (hm : 0 < M) (hs : ∑ i, β i*d i = M)
    (hc : 0 ≤ C) (hv : ∑ i, β i/d i ≤ M*V)
    (hk : ∀ i, a*β (π i)+b*β (σ i)+c*β (τ i) = -(d i^2-C)*β i) :
    ∑ i, (β i*d i/M)*(a/(d i*d (π i))+b/(d i*d (σ i))+c/(d i*d (τ i))) ≤ -1+C*V := by
  simp_rw [div_mul_eq_mul_div]
  have sd (f : ι → ℝ) : ∑ i, f i / M = (∑ i, f i)/M := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [sd, div_le_iff₀ hm]
  simp only [mul_add, sum_add_distrib]
  rw [kernel_transfer d β π hπ hd, kernel_transfer d β σ hσ hd,
    kernel_transfer d β τ hτ hd, ← sum_add_distrib, ← sum_add_distrib]
  have he (i : ι) : a*β (π i)/d i+b*β (σ i)/d i+c*β (τ i)/d i =
      -(β i*d i)+C*(β i/d i) := by
    rw [← add_div, ← add_div, hk]
    have h := hd i
    field_simp
    ring
  simp_rw [he]
  rw [sum_add_distrib, sum_neg_distrib, hs, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hv hc]

theorem harmonic_reduction {ι : Type} [Fintype ι] (d β : ι → ℝ)
    (π σ τ : Equiv.Perm ι) (a b c C V M E J cost p q U : ℝ)
    (hπ : ∀ i, π (π i) = i) (hσ : ∀ i, σ (σ i) = i) (hτ : ∀ i, τ (τ i) = i)
    (hd : ∀ i, 0 < d i) (hβ : ∀ i, 0 ≤ β i) (hm : 0 < M) (hs : ∑ i, β i*d i = M)
    (hc : 0 ≤ C) (hv : ∑ i, β i/d i ≤ M*V)
    (hk : ∀ i, a*β (π i)+b*β (σ i)+c*β (τ i) = -(d i^2-C)*β i)
    (hp : 0 < p) (hq : 0 < q) (hu : 0 ≤ U) (hup : U ≤ p-C) (huq : U ≤ q-C)
    (ha : a ≤ U) (hb : b ≤ 0) (hc' : c ≤ 0) (ht : a+b+c = -(E-C))
    (hpq : ∀ i, d i*d (π i) = p ∨ d i*d (π i) = q)
    (hcost : ∀ i, cost = a*(d i*d (π i)+p*q/(d i*d (π i)))+
      b*(d i*d (σ i)+p*q/(d i*d (σ i)))+c*(d i*d (τ i)+p*q/(d i*d (τ i)))) :
    let G := 2*(p*q)/(p+q)
    J+2*(E-C)*G+C*(p*q-G^2)*(1/p-V) ≤ J-cost := by
  intro G
  let w := fun i => β i*d i/M
  have hw (i) : 0 ≤ w i := div_nonneg (mul_nonneg (hβ i) (hd i).le) hm.le
  have sw : ∑ i, w i = 1 := by
    unfold w
    simp only [div_eq_mul_inv, ← sum_mul, hs, mul_inv_cancel₀ hm.ne']
  have hg : G^2 ≤ p*q := by
    unfold G
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (mul_pos hp hq).le (sq_nonneg (p-q))]
  have h := averaged_margin w (fun i => d i*d (π i)) (fun i => d i*d (σ i))
    (fun i => d i*d (τ i)) (p*q) G E C V U J cost a b c hw sw
    (fun i => mul_pos (hd i) (hd _)) (fun i => mul_pos (hd i) (hd _))
    (fun i => mul_pos (hd i) (hd _)) ha hb hc' ht hg hcost
    (kernel_average d β π σ τ a b c C V M hπ hσ hτ hd hm hs hc hv hk)
  have bound := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left
    (harmonic_bound p q C U G (p*q) _ hp hq hc hu hup huq rfl rfl (hpq i)) (hw i))
  simp_rw [mul_left_comm (w _) U] at bound
  rw [← mul_sum, ← sum_mul, sw] at bound
  simp only [div_eq_mul_inv] at bound ⊢
  linarith only [h,bound]

end Weber
#print axioms Weber.harmonic_reduction

namespace Weber
open Finset
theorem comparison_reduction {ι : Type} [Fintype ι] (w B : ι → ℝ)
    (p q C E F K J V cost : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hc : C ≤ p) (he : E^2 < p*q) (hf : F^2 ≤ p*q)
    (hs : ∑ i, w i = 1) (hb : ∀ i, B i = p ∨ B i = q)
    (havg : J+2*(E-C)*F+(p*q-F^2)*(1-C*V)-(p-C)*(∑ i, w i*penalty F (B i)) ≤ J-cost)
    (hend : 0 ≤ ∑ i, w i*(E^2+p*q*(1-2*E/K)-p*penalty E (B i))) :
    J+2*(E-C)*F+(p*q-F^2)*(1-C*V)-(p-C)*penalty F p -
      (1-C/p)*(p*q-F^2)/(p*q-E^2)*(E^2+p*q*(1-2*E/K)-p*penalty E p) ≤ J-cost := by
  let g := (1-C/p)*(p*q-F^2)/(p*q-E^2)
  let T := E^2+p*q*(1-2*E/K)
  have hg : 0 ≤ g := div_nonneg (mul_nonneg (sub_nonneg.mpr
    ((div_le_iff₀ hp).mpr (by simpa using hc))) (sub_nonneg.mpr hf)) (sub_nonneg.mpr he.le)
  have id (i : ι) :
      w i*((p-C)*penalty F p+g*(T-p*penalty E p)) =
      (p-C)*(w i*penalty F (B i))+g*(w i*(T-p*penalty E (B i))) := by
    rcases hb i with h|h
    · rw [h]; ring
    rw [h]
    have hcancel : (p-C)*(penalty F p-penalty F q) =
        g*p*(penalty E p-penalty E q) := cancel_pair p q E F C hp hq he
    linear_combination w i * hcancel
  have hh := sum_congr (s₁ := univ) rfl (fun i _ => id i)
  rw [← sum_mul, hs, sum_add_distrib, ← mul_sum, ← mul_sum] at hh
  change 0 ≤ ∑ i, w i*(T-p*penalty E (B i)) at hend
  change _ - g*(T-p*penalty E p) ≤ _
  linarith only [hh,havg,mul_nonneg hg hend]
end Weber
#print axioms Weber.comparison_reduction

namespace Weber
open Finset

theorem ratio_chord {ι : Type} [Fintype ι] (d β : ι → ℝ) (x w E : ℝ)
    (hx : 0 < x) (he : 0 < E) (hd : ∀ i, d i ∈ Set.Icc x w)
    (hb : ∀ i, 0 ≤ β i) (hs : ∑ i, β i = 1) (hm : ∑ i, β i*d i^2 = E) :
    ∑ i, β i/d i ≤ (∑ i, β i*d i)*((x^2+x*w+w^2-E)/(x*w*(E+x*w))) := by
  let A := (x^2+x*w+w^2-E)/(x*w*(E+x*w))
  let B := (x+w)/(x*w*(E+x*w))
  have h (i) : β i/d i - β i*d i*A ≤ B*(β i*E - β i*d i^2) := by
    have hi : 1/d i-A*d i ≤ B*(E-d i^2) := chord x w _ E hx he (hd i).1 (hd i).2
    convert mul_le_mul_of_nonneg_left hi (hb i) using 1 <;> ring
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_sub_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, ← sum_mul, hs, hm,
      one_mul, sub_self, mul_zero] at hh
  exact sub_nonpos.mp hh

noncomputable def corrected (x y w u : ℝ) := u - x*y/u - u^2/(2*w)

theorem corrected_mono (x y w u v : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ w) :
    corrected x y w u ≤ corrected x y w v := by
  have hw := hu.trans_le (huv.trans hv)
  have h : (v^2-u^2)/(2*w) ≤ v-u := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ 2*w-v-u by linarith)]
  rw [sub_div] at h
  unfold corrected
  linarith only [h,div_le_div_of_nonneg_left (mul_pos hx hy).le hu huv]

theorem mean_two {ι : Type} [Fintype ι] [DecidableEq ι] (f β : ι → ℝ)
    (k : ι) (x y : ℝ) (hk : f k = x) (hxy : x ≤ y) (hf : ∀ i, i ≠ k → y ≤ f i)
    (hb : ∀ i, 0 ≤ β i) (hs : ∑ i, β i = 1) (hc : β k ≤ 1/2) :
    (x+y)/2 ≤ ∑ i, β i*f i := by
  have h := sum_le_sum (s := univ.erase k) (fun i hi =>
    mul_le_mul_of_nonneg_left (hf i (mem_erase.mp hi).1) (hb i))
  rw [← sum_mul] at h
  have hh := sum_erase_add univ β (mem_univ k)
  rw [hs] at hh
  rw [← sum_erase_add _ _ (mem_univ k), hk]
  nlinarith only [h,congrArg (fun a => a*y) hh,
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hxy)]

theorem ratio_sharp {ι : Type} [Fintype ι] [DecidableEq ι] (d β : ι → ℝ)
    (k : ι) (x y w E M : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hyw : y ≤ w)
    (hk : d k = x) (hd : ∀ i, i ≠ k → y ≤ d i) (hw : ∀ i, d i ≤ w)
    (hb : ∀ i, 0 ≤ β i) (hs : ∑ i, β i = 1) (hc : β k ≤ 1/2)
    (hm : ∑ i, β i*d i = M) (he : ∑ i, β i*d i^2 = E) :
    (∑ i, β i/d i) ≤ M*((1-(E-(x^2+y^2)/2)/(2*w^2))/(x*y)) ∧
    (∑ i, β i/d i) ≤ M*(1/(x*y)) := by
  have hy := hx.trans_le hxy
  have hw' := hy.trans_le hyw
  have hmin : (x^2+y^2)/2 ≤ E := by
    rw [← he]
    apply mean_two (fun i => d i^2) β k _ _ (by rw [hk]) (by nlinarith) _ hb hs hc
    intro i hi
    exact pow_le_pow_left₀ hy.le (hd i hi) _
  have hmax : M ≤ w := by
    have h := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (hw i) (hb i))
    rwa [hm, ← sum_mul, hs, one_mul] at h
  have h := mean_two (fun i => corrected x y w (d i)) β k _ _
    (congrArg (corrected x y w) hk) (corrected_mono x y w x y hx hy hx hxy hyw)
    (fun i hi => corrected_mono x y w y _ hx hy hy (hd i hi) (hw i)) hb hs hc
  have left : (corrected x y w x + corrected x y w y)/2 = -((x^2+y^2)/2)/(2*w) := by
    unfold corrected
    field_simp
    ring
  have elem (i) : β i*corrected x y w (d i) =
      β i*d i - x*y*(β i/d i) - (β i*d i^2)*(2*w)⁻¹ := by
    unfold corrected
    ring
  rw [left] at h
  simp_rw [elem] at h
  rw [sum_sub_distrib, sum_sub_distrib, hm, ← mul_sum, ← sum_mul, he] at h
  have h0 : x*y*(∑ i, β i/d i) ≤ M-(E-(x^2+y^2)/2)/(2*w) := by
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  have h1 : M*((E-(x^2+y^2)/2)/(2*w^2)) ≤ (E-(x^2+y^2)/2)/(2*w) := by
    apply le_trans (mul_le_mul_of_nonneg_right hmax
      (div_nonneg (sub_nonneg.mpr hmin) (by positivity)))
    apply le_of_eq
    field_simp
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [h0,h1]
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [h0, div_nonneg (sub_nonneg.mpr hmin) (show 0 ≤ 2*w by positivity)]
end Weber
#print axioms Weber.ratio_chord
#print axioms Weber.ratio_sharp

namespace Weber
theorem geometric_constraint (x y z w h E F A L C a b c u v m n r : ℝ)
    (hxy : x^2 ≤ y^2) (hyz : y^2 ≤ z^2) (hzw : z^2 ≤ w^2)
    (hu : u ≤ 1/2) (hv : 0 ≤ v) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hs : u+v+m+n = 1) (he : u*x^2+v*y^2+m*z^2+n*w^2 = E)
    (hk1 : (x^2-C)*u+a*v+b*m+c*n = 0)
    (hk2 : a*u+(y^2-C)*v+c*m+b*n = 0)
    (ht : a+b+c = -(E-C)) (ha : 0 < a)
    (hA : 0 ≤ A) (hF : F = E+A) (hL : L = h^2-F) (hl : 0 < L)
    (hc : L*C = A*F) (hr : 0 ≤ r)
    (hgap : F ≤ 2*x*h-x^2-A)
    (hi : F-(A+(x^2+y^2)/2) = r*(2*x*h-x^2-A-F)) :
    (x^2+A)*(z^2-y^2-2*(F-(A+(x^2+y^2)/2))) ≤ r*L*(E-x^2) := by
  let Z := z^2-y^2
  let U := F-(A+(x^2+y^2)/2)
  let S := x^2-C+a
  let gap := 2*x*h-x^2-A-F
  have hg : 0 ≤ gap := sub_nonneg.mpr hgap
  have hX : 0 ≤ x^2+A := by positivity
  have hx : (x^2+A)*gap ≤ L*(x^2-C) := by
    rw [cut_square h x A F L C hL hc]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hS : 0 < S := by
    have h0 := nonneg_of_mul_nonneg_right ((mul_nonneg hX hg).trans hx) hl
    exact add_pos_of_nonneg_of_pos h0 ha
  have hU : (m+n)*Z ≤ U := by
    unfold Z U
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hxy),
      mul_nonneg hn (sub_nonneg.mpr hzw), he, hF, congrArg (fun t => t*y^2) hs]
  have hE : 0 ≤ E-x^2 := by
    have h0 := (mul_nonneg (add_nonneg hm hn) (sub_nonneg.mpr hyz)).trans hU
    unfold U at h0
    linarith
  have hrow : S ≤ (m+n)*((E-x^2)+2*S) := by
    unfold S
    linarith only [hk1,hk2,congrArg (fun t => t*(m+n)) ht,
      congrArg (fun t => t*(x^2-C+a)) hs,mul_nonneg hv (sub_nonneg.mpr hxy)]
  have bound := kernel_cut _ _ _ _ _ hS.le hE (sub_nonneg.mpr hyz) hrow hU
  rcases hg.eq_or_lt with h0|h0
  · have hz : U = 0 := hi.trans (by change r*gap = 0; rw [← h0, mul_zero])
    have hh : z^2-y^2-2*U ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ hS
      exact bound.trans (by rw [hz,zero_mul])
    exact (mul_nonpos_of_nonneg_of_nonpos hX hh).trans (mul_nonneg (mul_nonneg hr hl.le) hE)
  · exact cut_rescale S _ _ _ _ _ _ gap hE hr hl hX h0 hi
      (hx.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha.le) hl.le)) bound
end Weber
#print axioms Weber.geometric_constraint

namespace Weber
theorem gram_cap (x y C a : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hc : 0 ≤ C) (h1 : C ≤ x^2) (h2 : C ≤ y^2)
    (ha : a^2 ≤ (x^2-C)*(y^2-C)) :
    0 ≤ x*y-C ∧ a ≤ x*y-C := by
  have h : 0 ≤ x*y-C := by
    rcases le_total x y with h|h
    · nlinarith
    · nlinarith
  refine ⟨h, ?_⟩
  have hh : a^2 ≤ (x*y-C)^2 := by
    linarith only [ha, mul_nonneg hc (sq_nonneg (x-y))]
  nlinarith

theorem positive_coordinates (i j s a : ℝ)
    (x y z w h A H lo : ℝ)
    (hx : x = 1+2*s) (hy : y = x*(1+2*i)) (hz : z = x*(1+2*(j+s)))
    (hw : w = 1+2*(a+i+i^2+j*(1+j+2*s))) (hh : 2*h = w+x^2)
    (ha : A = x^2*a) (hH : H = 2*x*h-x^2-A) (hl : lo = A+(x^2+y^2)/2)
    (hs : 0 ≤ s) (ho : z ≤ w) (hg : lo ≤ H) :
    0 ≤ j+j^2-2*s^2 := by
  have id : H-lo+2*x*s*(w-z) = 2*x^2*(j+j^2-2*s^2) := by
    rw [hH,hl,ha,hz,hy,show h=(w+x^2)/2 by linarith, hw,hx]
    ring
  have hxp : 0 < x := by linarith
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*x^2 by positivity)
  rw [← id]
  exact add_nonneg (sub_nonneg.mpr hg) (mul_nonneg (by positivity) (sub_nonneg.mpr ho))
end Weber
#print axioms Weber.positive_coordinates
