/-
Le Chen. I4b, following SQ1 Q5d(c). No row at a cap satisfying the scale hypotheses of
I4a. Adapted from this project’s Ages modules, GapNoRow, GapRow. Adapted from
Sh/Decay/NoRow.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Winning
public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof

open Graphical Cell
open Ages (repin)
open Speed (grad)

universe v

namespace Diagram

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

variable {L : Time → ℝ}

/-- The row in the statement is indexed by nonnegative real times. All the cut and rescaling
arguments above use real durations. -/
lemma row_exists (X : Diagram Ω) (hm : ∀ t, Upright.Growth.mad X.law X.N t 0 = L t)
    (Y : Row L X.heights X.tilts ν) : Nonempty (X.GapRow ν cap) := by
  have hg : Tendsto (fun n => (Y.time n : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [Y.grow.eventually (eventually_ge_atTop b.toNNReal)] with n hn
    exact (Real.le_coe_toNNReal b).trans (NNReal.coe_le_coe.mpr hn)
  refine ⟨⟨fun n => Y.time n,Y.level,fun n => ?_,hg,fun n => ?_,fun n => ?_,
    fun n => ?_,?_⟩⟩
  · exact_mod_cast Y.one n
  · simp only [height,fluct,mean,score_zero,physical_coe,Y.record,← hm]
    rfl
  · simp only [width,height,tilt,physical_coe]
    exact Y.lower n
  · simp only [width,height,tilt,physical_coe]
    exact Y.upper n
  · intro A hA ε he
    simp only [width,height,tilt,physical_coe]
    exact Y.point A hA ε he

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include Y G in
lemma impossible : False := by
  obtain ⟨β,hb,hs⟩ := Y.nonzero G (fun _ he _ hd => Y.gain_lower G he hd) (Y.flat_negative G)
  have hp := Y.penalty G hb hs
  exact Y.too_few G hb (by norm_num : (0:ℝ) < 1/16) hp (Y.flat_deficit G hb hp)

end GapRow

end Diagram

end TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof

namespace TetrominoDeposition.Sh.UprightSecants.Decay

open Graphical NoRowProof

universe u

/-- BAR1 I4b, following SQ1 Q5d(c), Chapter 20. Once the scales and the displacement and past
estimates hold, the row is impossible throughout the allowed cap range. -/
theorem noRow : NoRow.{u} := by
  intro hi
  refine ⟨1,one_pos,?_⟩
  intro g L ν cap B h _ hs Y
  obtain ⟨Ω,ms,P,hp,N,_,hc⟩ := inputs_exist.{u} (Measure.dirac ((10,false) : Mark))
  let X : Diagram Ω := ⟨P,hp,N,hc.1,B,h⟩
  obtain ⟨G⟩ := X.setup (cap := cap) hi hs
  obtain ⟨R⟩ := X.row_exists (cap := cap) (hs.1 Ω P N hc.1).2 Y
  exact R.impossible G

end TetrominoDeposition.Sh.UprightSecants.Decay
