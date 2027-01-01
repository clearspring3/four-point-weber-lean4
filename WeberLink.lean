module

public import WeberGram
public import WeberRealize

@[expose] public section

namespace Weber
open Finset
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option maxHeartbeats 3000000
def Target (X : Four → V) (W : V) (t : ℝ) : Prop :=
  ‖(∑ i, ‖X i-t • W‖⁻¹ • (X i-t • W)) - ((1-t)*2) • W‖ ≤ t*2*‖W‖

theorem pair_cross (x y z w h t u D : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) (hD : D=x*y*z*w) :
    D*t*(u*(h/x*(h/y)+h/z*(h/w))) = t*h^2*u*(x*y+z*w) := by
  rw [hD]; field_simp; ring

theorem link (X : Four → V) (W : V) (t h L A F : ℝ)
    (hx : ∀ i, ‖X i‖ = 1) (hw : ∑ i, X i = W+W)
    (ht : 0 < t) (hh : 0 < h) (hl : L=t*‖W‖^2*h^2) (hf : F=h^2-L)
    (ha : A=(1-t)*L) (s : Frame) (ds : ∀ i, s.d i=h*‖X i-t • W‖)
    (aa : s.a=t*h^2*⟪X 0-W,X 1-W⟫) (bb : s.b=t*h^2*⟪X 0-W,X 2-W⟫)
    (cc : s.c=t*h^2*⟪X 0-W,X 3-W⟫) :
    ∃ J : ℝ, (∀ p q, p*q=s.D →
      Pack.numerator (s.d 0) (s.d 1) (s.d 2) (s.d 3) h A 1 (1*F) p q = 2*h^2*L*J*1^2) ∧
      (s.cost ≤ J → Target X W t) := by
  have dn (i) : 0 < ‖X i-t • W‖ := pos_of_mul_pos_right ((ds i) ▸ s.hd i : 0 < h*‖X i-t • W‖) hh.le
  have eq (i) : ‖X i-t • W‖⁻¹ = h/s.d i := by
    rw [ds]; have := dn i; field_simp
  let S := ∑ i, h/s.d i
  let T := ∑ i, (h/s.d i)⁻¹
  let Q := ∑ i, (h/s.d i)^2
  let R := ‖W‖^2
  let U := 4*t^3*R-4+(1-t)*((S-2)*(T-(1-t*R)*S+2*t*R*(1-t))+(1-t*R)*Q)
  refine ⟨s.D*U/2,?_,?_⟩
  · intro p q pq
    apply Pack.numerator_scaled _ _ _ _ _ _ _ _ R t _ _ _ _ (s.hd 0) (s.hd 1) (s.hd 2) (s.hd 3) hh hl hf ha pq
    dsimp [U,S,T,Q,Frame.D]
    simp only [Fin.sum_univ_four]
    ring
  · intro bound
    have m := vector_margin X W t hx hw (fun i => norm_pos_iff.mp (dn i))
    dsimp only at m
    simp_rw [eq] at m
    unfold Target
    simp_rw [eq]
    have cross : s.cost = s.D*t*(
      ⟪X 0-W,X 1-W⟫*(h/s.d 0*(h/s.d 1)+h/s.d 2*(h/s.d 3))+
      ⟪X 0-W,X 2-W⟫*(h/s.d 0*(h/s.d 2)+h/s.d 1*(h/s.d 3))+
      ⟪X 0-W,X 3-W⟫*(h/s.d 0*(h/s.d 3)+h/s.d 1*(h/s.d 2))) := by
      rw [Frame.cost,aa,bb,cc,mul_add (s.D*t),mul_add (s.D*t),
        pair_cross _ _ _ _ h t _ s.D (s.hd 0) (s.hd 1) (s.hd 2) (s.hd 3) rfl,
        pair_cross _ _ _ _ h t _ s.D (s.hd 0) (s.hd 2) (s.hd 1) (s.hd 3) (by unfold Frame.D; ring),
        pair_cross _ _ _ _ h t _ s.D (s.hd 0) (s.hd 3) (s.hd 1) (s.hd 2) (by unfold Frame.D; ring)]
    rw [cross] at bound
    have dp : 0 < s.D := mul_pos (mul_pos (mul_pos (s.hd 0) (s.hd 1)) (s.hd 2)) (s.hd 3)
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ (mul_pos dp ht)
    unfold U S T Q R at bound
    linarith only [bound,congrArg (fun r => s.D*r) m]
end Weber
#print axioms Weber.link
