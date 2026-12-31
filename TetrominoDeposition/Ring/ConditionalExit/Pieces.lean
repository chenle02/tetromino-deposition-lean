/-
Le Chen. The displacement lost by cutting a path at a distant visit. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalExit.Band
public import TetrominoDeposition.Ring.DyadicBox.Layers

import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Escape

open Graphical Lift Confined Box

variable {n : Counts} {m : Cell.Bits} {s t : Time} {x y q l : ℤ}
  {V J : Set ℤ} {v δ E : ℝ}

/-- The two pieces share the same test event. We retain the displacement
charge up to the visited site and discard the other nonnegative charge. -/
lemma two_pieces (hst : s ≤ t) (hδ : 0 ≤ δ) (ok : allSubintervals J s t v δ E n m)
    (h : traceLine n m s (Ioc s t) x y q V) (hV : V ⊆ J) (hl : l ∈ V) :
    (q:ℝ) - v*((t:ℝ)-s) ≤ 2*E - δ*|(x:ℝ)-l| := by
  obtain ⟨a,ha,r,p,U,W,hu,hw,rfl,rfl⟩ := cut_visit hst h hl
  have piece (a b : Time) (h₁ : s ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ t)
      (x y q : ℤ) (V : Set ℤ) (hv : V ⊆ J) (hr : traceLine n m a (Ioc a b) x y q V) :=
    ok a b h₁ h₂ h₃ (Ioc a b) (fun _ hz => ⟨hz.1,hz.2.le⟩)
      (fun _ hz => ⟨hz.1.le,hz.2⟩) (Ioc_subset_Ioc h₁ h₃) x y q V hv
      ((segment_ordinary _ _ _ _ _ _ _ _).mpr hr)
  have h₁ := piece a t ha.1 ha.2 le_rfl x l r U (union_subset_iff.mp hV).1 hu
  have h₂ := piece s a le_rfl ha.1 ha.2 l y p W (union_subset_iff.mp hV).2 hw
  unfold bound at h₁ h₂
  rw [Int.cast_add]
  linarith only [h₁,h₂,mul_nonneg hδ (abs_nonneg ((l:ℝ)-y))]

lemma visit_charge {D b z j : ℝ} (hb : 0 < b) (hj : 4*D ≤ j)
    (hx : |(x:ℝ)-z| ≤ D*b^2) (hl : j*b^2 ≤ |(l:ℝ)-z|) :
    3*j*b/8 ≤ 1/(2*b) * |(x:ℝ)-l| := by
  have tri := abs_sub_le (l:ℝ) x z
  rw [abs_sub_comm (l:ℝ) (x:ℝ)] at tri
  rw [one_div,le_inv_mul_iff₀ (by positivity)]
  linarith only [tri,hx,hl,mul_le_mul_of_nonneg_right hj (sq_nonneg b)]

lemma loss {D b z c j K : ℝ} (hb : 0 < b) (hj : 4*D ≤ j)
    (hK : 2*K*(c*j + Real.log (2 + (2*j+1))) ≤ j/4)
    (hst : s ≤ t) (hx : |(x:ℝ)-z| ≤ D*b^2)
    (h : traceLine n m s (Ioc s t) x y q V)
    (hV : V ⊆ {w : ℤ | |(w:ℝ)-z| ≤ (2*j+1)*b^2})
    (hl : ∃ l ∈ V, j*b^2 ≤ |(l:ℝ)-z|)
    (ok : allSubintervals {w : ℤ | |(w:ℝ)-z| ≤ (2*j+1)*b^2} s t v (1/(2*b))
      (K*b*(c*j + Real.log (2+(2*j+1)))) n m) :
    (q:ℝ) - v*((t:ℝ)-s) ≤ -(1/8)*j*b := by
  obtain ⟨l,hm,hl⟩ := hl
  have hbound := two_pieces hst (by positivity) ok h hV hm
  linarith only [hbound, visit_charge hb hj hx hl, mul_le_mul_of_nonneg_right hK hb.le]

end TetrominoDeposition.Ring.Escape
