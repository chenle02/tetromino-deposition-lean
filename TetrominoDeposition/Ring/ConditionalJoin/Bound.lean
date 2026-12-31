/-
Le Chen. The simultaneous line bound with prescribed confinement. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalJoin.Confine
public import TetrominoDeposition.Ring.ConditionalJoin.Translate

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Connections

open Graphical Lift Confined Box Escape

lemma line_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {B : ℝ → ℝ}
    {D C p K q v z u r L d₀ : ℝ} {s t : Time}
    (hm : MarkedClocks α P N M) (hj : fullJoin P N M v B D C p)
    (hst : s ≤ t) (ht : K*u^q ≤ (t:ℝ)-s) (hb : 0 < B ((t:ℝ)-s)) (hu : 1 ≤ u)
    (hC : 0 < C) (hL : 1 ≤ L) (hK : C + 2*L ≤ K) (h₀ : 1 ≤ d₀)
    (hc : ∀ j : ℝ, d₀ ≤ j → 1 ≤ r*j ∧ 2*L*(r*j + Real.log (2+(2*j+1))) ≤ j/4)
    (hd : d₀ ≤ K*u^q) (hD : 4*D ≤ K*u^q) (he : 16*(C*u^p) ≤ K*u^q)
    (hr : u ≤ r*(K*u^q))
    (hbox : let b := B ((t:ℝ)-s)
            ∀ R w : ℝ, 1 ≤ R → 1 ≤ w →
            P.real {ω | ¬ allSubintervals {x : ℤ | |(x:ℝ)-z| ≤ R*b^2} s t v (1/(2*b))
              (L*b*(w + Real.log (2+R))) (N ω) (M ω)} ≤ L * Real.exp (-w)) :
    let T := (t:ℝ)-s
    let b := B T
    let I := {x : ℤ | |(x:ℝ)-z| ≤ D*b^2}
    let J := {x : ℤ | |(x:ℝ)-z| ≤ K*b^2*u^q}
    let h := v*T - K*b*u^q
    P.real {ω | joins I J h (traceLine (N ω) (M ω) s (Ioc s t))}ᶜ ≤ K*Real.exp (-u) := by
  intro T b I J h
  have hpos : 0 < C*u^p := by positivity
  have htime : C*u^p ≤ (t:ℝ)-s := by linarith only [he,ht,hpos]
  have hfree := translated_join hm hj hst z u hu htime
  dsimp only at hfree
  rw [show C * B ((t:ℝ)-s) * u^p = C*u^p * B ((t:ℝ)-s) by ring] at hfree
  have hexit := far_bound hst hb hL h₀ hc hd hD hbox
  unfold h J
  rw [show K*b^2*u^q = K*u^q*b^2 by ring, show K*b*u^q = K*u^q*b by ring]
  refine (failure_union hb hpos he).trans ((add_le_add hfree hexit).trans ?_)
  calc
    _ ≤ C * Real.exp (-u) + (2*L) * Real.exp (-u) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg hr)) (by positivity))
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le

end TetrominoDeposition.Ring.Connections
