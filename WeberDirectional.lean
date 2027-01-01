module

public import WeberFull

@[expose] public section

namespace Mathoverflow516643
set_option maxHeartbeats 2000000

theorem directional_general {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    ∀ (x : Fin 4 → V)
    (hx : ∀ i, ‖x i‖ = 1) (ho : 0 ∈ convexHull ℝ (Set.range x)),
    let v := ∑ i, x i
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, s • v ≠ (2 : ℝ) • x i) →
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(∑ i, ‖(2 : ℝ) • x i - t • v‖⁻¹ • ((2 : ℝ) • x i - t • v)) -
        (1 - t) • v‖ ≤ t * ‖v‖ := by
  intro x hx ho v hn t ht
  let W := (1/2 : ℝ) • v
  have eq : v = (2:ℝ) • W := by
    unfold W; rw [smul_smul]; norm_num
  have hw : ∑ i, x i = W+W := eq.trans (two_smul ℝ W)
  have ne (i) : x i ≠ W := by
    intro he
    apply hn 1 ⟨by norm_num, le_rfl⟩ i
    rw [one_smul,he,eq]
  have m := Weber.full_target x W hx hw ho ne t ht
  have term (i) : ‖(2 : ℝ) • x i - t • v‖⁻¹ • ((2 : ℝ) • x i - t • v) =
      ‖x i-t • W‖⁻¹ • (x i-t • W) := by
    rw [eq,smul_comm t (2:ℝ),← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (show (0:ℝ)<2 by norm_num),mul_inv,smul_smul]
    congr 1
    ring
  simp_rw [term]
  rw [eq,smul_smul (1-t) (2:ℝ) W,norm_smul,Real.norm_eq_abs,abs_of_pos (show (0:ℝ)<2 by norm_num),← mul_assoc]
  exact m
-- Statement from google-deepmind/formal-conjectures PR 13268, MathOverflow 516643.
theorem directional_bound :
    ∀ (k : ℕ) (x : Fin 4 → EuclideanSpace ℝ (Fin k))
    (hx : ∀ i, ‖x i‖ = 1) (ho : 0 ∈ convexHull ℝ (Set.range x)),
    let v := ∑ i, x i
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, s • v ≠ (2 : ℝ) • x i) →
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(∑ i, ‖(2 : ℝ) • x i - t • v‖⁻¹ • ((2 : ℝ) • x i - t • v)) -
        (1 - t) • v‖ ≤ t * ‖v‖ := by
  intro k
  exact directional_general
end Mathoverflow516643

#print axioms Mathoverflow516643.directional_bound
