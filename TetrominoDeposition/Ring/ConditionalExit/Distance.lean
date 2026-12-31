/-
Le Chen. A simultaneous bound for exits from a larger interval of starts. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalExit.Pieces
public import TetrominoDeposition.Ring.ConditionalExit.Tails

import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Escape

open Graphical Lift Confined Box

/-- A high-reward path from the D-width inner interval leaves the open
d-width interval. Both distances are computed from the same centre. -/
def far (s t : Time) (v b z D d : ℝ) (n : Counts) (m : Cell.Bits) : Prop :=
  ∃ (x y q : ℤ) (V : Set ℤ), |(x:ℝ)-z| ≤ D*b^2 ∧ traceLine n m s (Ioc s t) x y q V ∧
    v*((t:ℝ)-s) - (1/8)*d*b < (q:ℝ) ∧ ∃ l ∈ V, d*b^2 ≤ |(l:ℝ)-z|

/-- At fixed duration and centre, all failures are covered by the dyadic
distance bands. This form also allows more starting sites for L:rc-join. -/
lemma far_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits} {s t : Time} {v b z D d K c d₀ : ℝ}
    (hst : s ≤ t) (hb : 0 < b) (hK : 1 ≤ K) (h₀ : 1 ≤ d₀)
    (hc : ∀ j : ℝ, d₀ ≤ j → 1 ≤ c*j ∧ 2*K*(c*j + Real.log (2+(2*j+1))) ≤ j/4)
    (hd : d₀ ≤ d) (hD : 4*D ≤ d)
    (hbox : ∀ R u : ℝ, 1 ≤ R → 1 ≤ u →
      P.real {ω | ¬ allSubintervals {w : ℤ | |(w:ℝ)-z| ≤ R*b^2} s t v (1/(2*b))
        (K*b*(u + Real.log (2+R))) (N ω) (M ω)} ≤ K * Real.exp (-u)) :
    P.real {ω | far s t v b z D d (N ω) (M ω)} ≤ (2*K)*Real.exp (-(c*d)) := by
  let radius := fun k : ℕ => d*2^k
  let F := fun k : ℕ => {ω |
    ¬ allSubintervals {w : ℤ | |(w:ℝ)-z| ≤ (2*radius k+1)*b^2} s t v (1/(2*b))
      (K*b*(c*radius k + Real.log (2+(2*radius k+1)))) (N ω) (M ω)}
  have hd' := zero_lt_one.trans_le (h₀.trans hd)
  have grow (k : ℕ) : d ≤ radius k :=
    le_mul_of_one_le_right hd'.le (one_le_pow₀ one_le_two)
  have hF (k : ℕ) : P.real (F k) ≤ K * Real.exp (-(c*(d*2^k))) := by
    have hk := hd.trans (grow k)
    exact hbox (2*radius k+1) (c*radius k) (by linarith only [h₀,hk]) (hc _ hk).1
  apply le_trans _ (union_tail hK (hc _ hd).1 F hF)
  refine measureReal_mono ?_ (measure_ne_top P _)
  rintro ω ⟨x,y,q,V,hx,path,hq,visit⟩
  obtain ⟨k,hV,hl⟩ := band hd' (sq_pos_of_pos hb) (finite_trace path) visit
  apply mem_iUnion.mpr
  refine ⟨k,?_⟩
  intro ok
  have h := loss hb (hD.trans (grow k)) (hc _ (hd.trans (grow k))).2 hst hx path hV hl ok
  linarith only [h,hq,mul_le_mul_of_nonneg_right (grow k) hb.le]

end TetrominoDeposition.Ring.Escape
