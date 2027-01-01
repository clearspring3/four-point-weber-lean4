module

public import WeberRows
public import WeberCoordinates
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FunProp

@[expose] public section

namespace Weber.Pack
set_option maxHeartbeats 5000000

theorem homogeneous_harm (x y z w h A lo hi p q r F : ℝ)
    (hf : lo+r*hi = (1+r)*F) :
    harmonicPoly x y z w h A lo hi p q r =
      (1+r)^3*harmonicPoly x y z w h A F 0 p q 0 := by
  unfold harmonicPoly
  dsimp
  rw [hf]
  generalize x*y*(z+w)+z*w*(x+y) = Z
  generalize x*y+z*w+(x+y)*(z+w) = S
  generalize x+y+z+w = T
  generalize x*x+x*w+w*w = U
  generalize x*w = W
  generalize p*q = D
  generalize p+q = M
  generalize (p-q)^2 = I
  generalize 1+r = B
  ring

theorem homogeneous_alt (x y z w h A lo hi p q r F : ℝ)
    (hf : lo+r*hi = (1+r)*F) :
    comparisonPoly x y z w h A lo hi p q r =
      (1+r)^6*comparisonPoly x y z w h A F 0 p q 0 := by
  unfold comparisonPoly
  dsimp
  rw [hf]
  generalize x*y*(z+w)+z*w*(x+y) = Z
  generalize x*y+z*w+(x+y)*(z+w) = S
  generalize x+y+z+w = T
  generalize x*x+x*w+w*w = U
  generalize x*w = W
  generalize p*q = D
  generalize p+q = M
  generalize h*h-A = K
  generalize 1+r = B
  ring


def ValidI (x y z w h A F : ℝ) : Prop :=
  let Y := fun p q => harmonicPoly x y z w h A F 0 p q 0
  0 ≤ Y (x*z) (y*w) ∧ 0 ≤ Y (y*z) (x*w) ∧
    (0 ≤ Y (x*y) (z*w) ∨
      ((x*y+z*w)*F ≤ 2*(x*y*(z*w)) ∧ 0 ≤ comparisonPoly x y z w h A F 0 (x*y) (z*w) 0))

theorem valid_closed (x y z w h A : ℝ) : IsClosed {F | ValidI x y z w h A F} := by
  have ch (p q : ℝ) : IsClosed {F | 0 ≤ harmonicPoly x y z w h A F 0 p q 0} := by
    apply isClosed_le continuous_const
    unfold harmonicPoly
    fun_prop
  have ca : IsClosed {F | 0 ≤ comparisonPoly x y z w h A F 0 (x*y) (z*w) 0} := by
    apply isClosed_le continuous_const
    unfold comparisonPoly
    fun_prop
  have cg : IsClosed {F : ℝ | (x*y+z*w)*F ≤ 2*(x*y*(z*w))} :=
    isClosed_le (by fun_prop) continuous_const
  exact (ch _ _).inter ((ch _ _).inter ((ch _ _).union (cg.inter ca)))

theorem first_closed (x y z w h A lo hi F : ℝ) (hl : lo ≤ F) (hu : F ≤ hi)
    (H : ∀ r : ℝ, 0 ≤ r →
      let Y := fun p q => harmonicPoly x y z w h A lo hi p q r
      0 ≤ Y (x*z) (y*w) ∧ 0 ≤ Y (y*z) (x*w) ∧
        (0 ≤ Y (x*y) (z*w) ∨
          ((x*y+z*w)*(lo+r*hi)-2*(x*y*(z*w))*(1+r)<0 ∧
           0 ≤ comparisonPoly x y z w h A lo hi (x*y) (z*w) r))) :
    ValidI x y z w h A F := by
  have aux (u r : ℝ) (hr : 0 ≤ r) (hf : lo+r*hi=(1+r)*u) : ValidI x y z w h A u := by
    have g (p q : ℝ) (hp : 0 ≤ harmonicPoly x y z w h A lo hi p q r) :
        0 ≤ harmonicPoly x y z w h A u 0 p q 0 := by
      rw [homogeneous_harm _ _ _ _ _ _ _ _ _ _ _ _ hf] at hp
      exact nonneg_of_mul_nonneg_right hp (by positivity)
    obtain ⟨h0,h1,h2⟩ := H r hr
    refine ⟨g _ _ h0,g _ _ h1,?_⟩
    rcases h2 with h2|⟨hg,h2⟩
    · exact Or.inl (g _ _ h2)
    rw [homogeneous_alt _ _ _ _ _ _ _ _ _ _ _ _ hf] at h2
    refine Or.inr ⟨?_,nonneg_of_mul_nonneg_right h2 (by positivity)⟩
    rw [hf] at hg
    apply le_of_mul_le_mul_right _ (show 0 < 1+r by positivity)
    linarith
  rcases eq_or_ne lo hi with h0|h0
  · exact aux F 0 le_rfl (by linarith)
  have sub : Set.Ico lo hi ⊆ {u | ValidI x y z w h A u} := by
    intro u hu
    obtain ⟨r,hr,hf,_⟩ := interpolation_parameter _ _ _ hu.1 hu.2
    exact aux u r hr hf
  have ht := closure_minimal sub (valid_closed x y z w h A)
  rw [closure_Ico h0] at ht
  exact ht ⟨hl,hu⟩
end Weber.Pack
#print axioms Weber.Pack.first_closed
