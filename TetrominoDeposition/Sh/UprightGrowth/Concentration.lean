/-
Le Chen. I1. E:sh-equilibrium-3, Chapter 20. Clock computation adapted from
Sh/AnchorConcentrated.
-/
module

public import TetrominoDeposition.Sh.UprightGrowth.Physical
public import TetrominoDeposition.Sh.Speed.Assembly

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Growth

open Graphical Cell

universe u

lemma clock : chordClock (Measure.dirac ((1,true) : Mark)) = 1 := by
  have e : chordClock (Measure.dirac ((1,true) : Mark)) =
      Landing.width (1,true) *
        (((Landing.width (1,true) : ℝ) - 1) / 2 + chordEdge (1,true)) := by
    unfold chordClock
    rw [Finset.sum_eq_single ((1,true) : Mark)]
    · simp
    · intro b _ hb
      simp [measureReal_def, hb.symm]
    · simp
  rw [e, show Landing.width ((1,true) : Mark) = 1 by decide +kernel]
  norm_num [chordEdge]

/-- K2b at tilt 4u. The physical score is exactly four times the bar
score, so the same threshold absorbs the centering error at every site. -/
theorem concentration : Concentration.{u} := by
  intro U hU
  obtain ⟨C,c,hC,hc,h⟩ := Sh.Speed.comparison.{u} (Measure.dirac ((1,true) : Mark))
    (by rw [clock]; exact one_pos) (4*U) (by positivity)
  refine ⟨C,c,hC,hc,?_⟩
  intro Ω _ P _ N hn u hu t g r
  have est (i : ℤ) := h Ω P N _ (inputs hn) t t.coe_nonneg (4*u)
    (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]; gcongr) i
  simp only [chordScore, chordTime, chordSpeed, clock, div_one, Real.toNNReal_coe] at est
  have deficit (i : ℤ) :
      0 ≤ t * (4*g) - (∫ ω, physical N t u i ω ∂P) ∧
        t * (4*g) - (∫ ω, physical N t u i ω ∂P) ≤ C*r := by
    rw [show 4*g = velocity P N (fun _ _ => (1,true)) (4*u) by
      unfold g speed; ring]
    exact ⟨(est i).2.1,(est i).2.2.1⟩
  have hCr : 0 ≤ C*r := mul_nonneg hC.le (Real.sqrt_nonneg _)
  refine ⟨sub_nonneg.mpr (mean_le hn t u),?_,?_⟩
  · rw [mean_eq hn]; linarith only [(deficit 0).2,hCr]
  intro i x hx
  refine le_trans ?_ ((est i).2.2.2 x (hCr.trans hx))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [normalized hn t u i] with ω hw he
  change x < |field N t u i ω - t*g| at he
  change x ≤ |physical N t u i ω - ∫ w, physical N t u i w ∂P|
  rw [hw] at he
  obtain ⟨h₁,h₂⟩ := deficit i
  rcases lt_abs.mp he with e|e
  · exact le_abs.mpr (.inl (by linarith))
  · exact le_abs.mpr (.inr (by linarith))

end TetrominoDeposition.Sh.Upright.Growth
