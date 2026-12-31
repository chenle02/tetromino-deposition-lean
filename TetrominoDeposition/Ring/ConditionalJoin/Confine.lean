/-
Le Chen. Confining every connection by excluding one distant-visit event. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalJoin.Target
public import TetrominoDeposition.Ring.ConditionalExit.Distance

import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Connections

open Graphical Lift Confined Box Escape

variable {s t : Time} {z D b v e d : ℝ} {n : Counts} {m : Cell.Bits}

/-- The inner sites are at most D widths from z. A path satisfying the
line bound with allowance e cannot leave d widths on the good event. -/
lemma confine (hb : 0 < b) (he : 0 < e) (hed : 16*e ≤ d)
    (h : joins {x : ℤ | |(x:ℝ)-z| ≤ D*b^2} univ (v*((t:ℝ)-s) - e*b)
      (traceLine n m s (Ioc s t))) (safe : ¬ far s t v b z D d n m) :
    joins {x : ℤ | |(x:ℝ)-z| ≤ D*b^2} {x : ℤ | |(x:ℝ)-z| ≤ d*b^2}
      (v*((t:ℝ)-s) - d*b) (traceLine n m s (Ioc s t)) := by
  intro x hx y hy
  obtain ⟨q,V,_,hq,path⟩ := h x hx y hy
  have hmul := mul_le_mul_of_nonneg_right hed hb.le
  have hpos := mul_pos he hb
  refine ⟨q,V,?_,by linarith only [hq,hmul,hpos],path⟩
  intro l hl
  exact le_of_not_gt fun hfar =>
    safe ⟨x,y,q,V,hx,path,by linarith only [hq,hmul,hpos],l,hl,hfar.le⟩

lemma failure_union {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits}
    (hb : 0 < b) (he : 0 < e) (hed : 16*e ≤ d) :
    let I := {x : ℤ | |(x:ℝ)-z| ≤ D*b^2}
    let J := {x : ℤ | |(x:ℝ)-z| ≤ d*b^2}
    let R := fun ω => traceLine (N ω) (M ω) s (Ioc s t)
    P.real {ω | joins I J (v*((t:ℝ)-s) - d*b) (R ω)}ᶜ ≤
      P.real {ω | ¬ joins I univ (v*((t:ℝ)-s) - e*b) (R ω)} +
      P.real {ω | far s t v b z D d (N ω) (M ω)} := by
  intro I J R
  refine le_trans (measureReal_mono ?_ (measure_ne_top P _)) (measureReal_union_le _ _)
  intro ω bad
  by_cases h : joins I univ (v*((t:ℝ)-s) - e*b) (R ω)
  · exact Or.inr (of_not_not fun safe => bad (confine hb he hed h safe))
  · exact Or.inl h

end TetrominoDeposition.Ring.Connections
