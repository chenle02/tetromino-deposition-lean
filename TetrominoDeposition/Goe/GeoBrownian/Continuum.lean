/- Le Chen. At a fixed output the strip and a linear envelope for Brownian motion give an
attained maximum. Adapted from Goe/StationaryBMax.lean, adding drift and using the
supplied measurable kernel. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Parabola
public import TetrominoDeposition.Goe.Line.Growth

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace TetrominoDeposition.Goe.Geo.Tilt

private lemma eventually_bounded {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (C : ℝ) (f : ℝ → Ω → Prop)
    (e : ∀ u, 1 ≤ u → P {ω | ¬ f u ω} ≤ ENNReal.ofReal (C * Real.exp (-u))) :
    ∀ᵐ ω ∂P, ∃ u, 1 ≤ u ∧ f u ω := by
  rw [ae_iff]
  have he : Tendsto (fun u : ℝ => ENNReal.ofReal (C * Real.exp (-u))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto he ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  refine le_trans (measure_mono ?_) (e u hu)
  exact fun _ h hf => h ⟨u, hu, hf⟩

theorem continuumCut : ContinuumCut := by
  intro Ω S _ _ P _ Q _ k B strip hb h p x hh mk ck f
  have cf (q : Ω × S) : Continuous (f q) :=
    ((hb.continuous q.2).add (continuous_const.mul continuous_id)).add
      ((ck q.1).comp (continuous_id.prodMk (continuous_const (y := x))))
  constructor
  · let d := range fun z : ℚ => (z : ℝ)
    have hd : Dense d := Rat.denseRange_cast
    let : Countable d := (countable_range _).to_subtype
    simp_rw [← fun q => hd.ciSup' (cf q)]
    apply Measurable.iSup
    intro y
    have mb := hb.measurable
    unfold f
    fun_prop
  obtain ⟨c,C,l,hc,_,hs⟩ := strip
  have a := eventually_bounded (P := Q) (Line.growthConst 2)
    (fun u s => ¬ ∃ z : ℝ, Line.growthConst 2 * √u * (√1 + |z - 0| / √1) < |B s z - B s 0|)
    (fun u hu => by simpa only [not_not] using Line.growth_tail hb 0 one_pos hu)
  have b := eventually_bounded (P := P) C _ (hs h x · hh)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae b,
    Measure.quasiMeasurePreserving_snd.ae a] with q hk hg
  obtain ⟨u,_,hstrip⟩ := hk
  obtain ⟨v,_,he⟩ := hg
  let D := Line.growthConst 2 * √v
  apply attained (cf q) (A := D + C * h ^ (1/3:ℝ) * u^l) (M := D + |p|)
    (x := x) (show 0 < c/h by positivity)
  intro y
  have g : |B q.2 y| ≤ D * (1 + |y|) := by
    simpa [D,hb.pinned] using not_lt.mp (fun hl => he ⟨y, hl⟩)
  have s := (hstrip x ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩ y).2
  have e : p*y ≤ |p| * |y| := by rw [← abs_mul]; exact le_abs_self _
  unfold f
  rw [show c / h * (x-y)^2 = c * ((x-y)^2/h) by ring]
  linarith only [(le_abs_self _).trans g,s,e]

end TetrominoDeposition.Goe.Geo.Tilt
