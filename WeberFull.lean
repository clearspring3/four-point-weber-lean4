module

public import WeberSorted
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace Weber
open Finset
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem full_target (X : Four → V) (W : V)
    (hx : ∀ i, ‖X i‖ = 1) (hw : ∑ i, X i = W+W)
    (ho : 0 ∈ convexHull ℝ (Set.range X)) (hn : ∀ i, X i ≠ W)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : Target X W t := by
  by_cases hz : W = 0
  · subst W
    simp [Target,hx,hw]
  have hr := norm_pos_iff.mpr hz
  have hr' := strict_radius X W hx ho hw hn
  have interior : Set.Ioo (0:ℝ) 1 ⊆ {s | Target X W s} := by
    intro s hs
    let p := Tuple.sort (fun i => ‖X i-s • W‖)
    have ep : Set.range (X ∘ p) = Set.range X := by
      ext v
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨p i,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨p.symm i,by simp⟩
    have H := sorted_target (X ∘ p) W s (fun i => hx _) ((Equiv.sum_comp p X).trans hw)
      (by rwa [ep]) hr hr' hs.1 hs.2 (Tuple.monotone_sort (fun i => ‖X i-s • W‖))
    unfold Target at H
    simp only [Function.comp_apply] at H
    rw [Equiv.sum_comp p (fun i => ‖X i-s • W‖⁻¹ • (X i-s • W))] at H
    exact H
  have nz (i) : ‖X i-t • W‖ ≠ 0 := by
    rw [norm_ne_zero_iff,sub_ne_zero]
    intro he
    have m := hx i
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at m
    linarith [mul_le_mul_of_nonneg_right ht.2 hr.le]
  have hcl : t ∈ closure {s | Target X W s} := by
    apply closure_mono interior
    rwa [closure_Ioo (show (0:ℝ) ≠ 1 by norm_num)]
  have hcont : ContinuousAt (fun s : ℝ =>
      ‖(∑ i, ‖X i-s • W‖⁻¹ • (X i-s • W)) - ((1-s)*2) • W‖) t := by
    fun_prop (disch := exact nz _)
  by_contra bad
  have cr : ContinuousAt (fun s : ℝ => s*2*‖W‖) t := by fun_prop
  have ev := cr.eventually_lt hcont (lt_of_not_ge bad)
  obtain ⟨s,hs,hs'⟩ := mem_closure_iff_nhds.mp hcl _ ev
  exact (not_lt_of_ge (show Target X W s from hs')) hs
#print axioms Weber.full_target
end Weber
