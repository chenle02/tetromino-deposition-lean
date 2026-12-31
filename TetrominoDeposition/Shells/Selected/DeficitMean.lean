/-
Le Chen. The deficit at one site is comparable to the physical height scale. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Selected.DeficitBlocks
public import TetrominoDeposition.Shells.Selected.DeficitCompare
public import TetrominoDeposition.Shells.Selected.DeficitMoment
public import TetrominoDeposition.Shells.Selected.DeficitScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Variables (Scales)
open Graphical (Counts)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Cell.Bits} {α : unitInterval} {S : Scales} {v : ℝ → ℝ}

lemma deficit_mean (h : MarkedClocks α P N B) (hs : S.Physical v)
    (hf : Fixed P S (v 0) (flat N B)) :
    ∃ d K : ℝ, 0 < d ∧ 0 < K ∧ ∀ᶠ t : ℝ in atTop,
      d*S.B t ≤ v 0*t - (∫ ω, flat N B t ω ∂P) ∧
      v 0*t - (∫ ω, flat N B t ω ∂P) ≤ K*S.B t := by
  obtain ⟨c,C,τ,hc,hC,hτ,hh⟩ := hf
  obtain ⟨m,θ,hm,hθ,hu,hg⟩ := deficit_scale hs hc hτ C
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm'
  have hl := (tendsto_id.const_mul_atTop hm₀).eventually hh
  refine ⟨(c^2*θ^2/64)/((1+c*θ/8)*θ),C/τ,by positivity,div_pos (zero_lt_one.trans_le hC) hτ,?_⟩
  filter_upwards [eventually_ge_atTop S.t₀,hh,hl] with t ht hx hy
  have hb := hs.pos t (zero_lt_one.trans_le (hs.t₀_ge.trans ht))
  have ha := (div_pos hθ hb).le
  refine ⟨deficit_compare hx.1 hb hc hθ hm hx.2.1 ?_ ?_,
    deficit_upper hx.1 hb hτ hx.2.2.1 hx.2.2.2⟩
  · simp only [mul_sub,Real.exp_sub]
    exact (Cell.score_exp_int (Cell.cell_inputs h) .output 0 0 t.toNNReal _).div_const _
  · apply le_trans (flat_blocks h t (v 0*t) m ha)
    rw [show (m:ℝ)*(v 0*t) = v 0*(m*t) by ring]
    exact (deficit_major ha (hg t ht) hy.2.2.1 hy.2.2.2).trans hu

end TetrominoDeposition.Shells.Selected
