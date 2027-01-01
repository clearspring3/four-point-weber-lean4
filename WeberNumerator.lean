module

public import Mathlib.Tactic.LinearCombination
public import WeberConvert

@[expose] public section

namespace Weber.Pack

theorem cut_clear (x y z h A E F L lo hi r b : ℝ)
    (hb : b = 1+r) (hf : lo+r*hi = b*F) (he : E = F-A) (hl : L = h^2-F)
    (hg : (x^2+A)*(z^2-y^2-2*(F-lo)) ≤ r*L*(E-x^2)) :
    0 ≤ r*(b*h*h-(lo+r*hi))*((lo+r*hi)-b*A-b*x*x) -
      (x*x+A)*b*(b*(z*z-y*y)-2*r*(hi-lo)) := by
  have hu : r*(hi-lo) = b*(F-lo) := by
    linear_combination hf + lo*hb
  rw [hf,mul_assoc (2:ℝ) r,hu]
  convert mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hg) using 1
  rw [he,hl]
  ring

theorem margin_numerator (t R h L F A S T Q D J Td Z Sd : ℝ)
    (hl : L = t*R*h^2) (hf : F = h^2-L) (ha : A = (1-t)*L)
    (hs : D*S = h*Z) (ht : h*T = Td) (hq : D*(S^2-Q) = 2*h^2*Sd)
    (hj : 2*J = D*(4*t^3*R-4+(1-t)*((S-2)*(T-(1-t*R)*S+2*t*R*(1-t))+
      (1-t*R)*Q))) :
    2*h^2*L*J = 4*D*((h^2-F-A)^2-h^2*(h^2-F))+
      A*((h*Z-2*D)*(h*Td+2*A)+2*h*F*Z-2*h^2*F*Sd) := by
  have hz : h*Z=D*S := hs.symm
  rw [← ht, hz,show 2*h*F*Z=2*F*(D*S) by rw [hs];ring,
    show 2*h^2*F*Sd=F*(D*(S^2-Q)) by rw [hq];ring,hf,ha,hl]
  linear_combination h^2*(t*R*h^2)*hj
end Weber.Pack
#print axioms Weber.Pack.margin_numerator
#print axioms Weber.Pack.cut_clear
namespace Weber.Pack
theorem symmetric_sums (x y z w h : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) (hh : 0 < h) :
    let D := x*y*z*w
    let S := h/x+h/y+h/z+h/w
    let T := (h/x)⁻¹+(h/y)⁻¹+(h/z)⁻¹+(h/w)⁻¹
    let Q := (h/x)^2+(h/y)^2+(h/z)^2+(h/w)^2
    D*S = h*(x*y*(z+w)+z*w*(x+y)) ∧ h*T = x+y+z+w ∧
      D*(S^2-Q) = 2*h^2*(x*y+z*w+(x+y)*(z+w)) := by
  dsimp
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem numerator_scaled (x y z w h A L F R t J p q b : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (hh : 0 < h)
    (hl : L = t*R*h^2) (hf : F = h^2-L) (ha : A = (1-t)*L)
    (hd : p*q = x*y*z*w)
    (hj : let S := h/x+h/y+h/z+h/w
          let T := (h/x)⁻¹+(h/y)⁻¹+(h/z)⁻¹+(h/w)⁻¹
          let Q := (h/x)^2+(h/y)^2+(h/z)^2+(h/w)^2
          2*J = x*y*z*w*(4*t^3*R-4+(1-t)*((S-2)*(T-(1-t*R)*S+2*t*R*(1-t))+
            (1-t*R)*Q))) :
    numerator x y z w h A b (b*F) p q = 2*h^2*L*J*b^2 := by
  obtain ⟨h1,h2,h3⟩ := symmetric_sums x y z w h hx hy hz hw hh
  have hn := margin_numerator t R h L F A _ _ _ _ J _ _ _ hl hf ha h1 h2 h3 hj
  unfold numerator
  rw [hd,show L=h^2-F by linarith]
  apply jnum_eq
  rw [show h^2-F=L by linarith] at *
  exact hn
end Weber.Pack
#print axioms Weber.Pack.numerator_scaled
