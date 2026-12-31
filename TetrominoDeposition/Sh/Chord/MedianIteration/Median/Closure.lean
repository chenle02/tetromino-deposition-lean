/-
Le Chen. P:sh-chord A4a. The median ramp and its change estimates. Use the two-sided jar
comparison at the actual physical tilt. Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Median.Translation
public import TetrominoDeposition.Sh.Track.Width

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell Cell.Chord

namespace Median

variable {T : Time} {v : ℝ → ℝ} {X a w r : ℝ}

/-- On a regular subinterval, derive the square-root bound directly from
A1 and the numerical period estimate. -/
lemma scales {K ζ : ℝ} (hv : ConvexOn ℝ univ v)
    (hX : 2040000 ≤ X) (hK : 1 ≤ K) (hz : 0 < ζ) (hz' : ζ ≤ 1)
    (ht : RangeCutoff v a (periodRatio X) T)
    (hu : Relevant (powers X K ζ) v a w T r) :
    RampScales T (periodRatio X) (fun t => heightScale (powers X K ζ) v a w t r) := by
  let R := periodRatio X
  let H := powers X K ζ
  let Y := fun t : Time => heightScale H v a w t r
  have hX' : 204000 ≤ X := by linarith
  obtain ⟨hH,hR,_,_,hb⟩ := parameterBounds X K ζ hX' hK hz hz'
  have hr : 1 ≤ R := by exact le_trans (by norm_num : (1:ℝ) ≤ 2) hR
  have hR' := zero_lt_one.trans_le hr
  have hτ : R^H.τ ≤ 2 := by simpa using hb 1 zero_le_one (by simpa using hX')
  have hp := zero_lt_one.trans_le ht.time
  have hT := zero_lt_one.trans_le (Slope.scale_solution hH hv hu.1 ht.time hu.2.2.1).1
  refine ⟨hp,hT,?_⟩
  intro t hl ht'
  have he : (t:ℝ) ≤ T := by exact_mod_cast ht'
  have hm := window_time ht.time hR ht.tiny (s := (t:ℝ)) ⟨hl,by linarith⟩
  have hy := zero_lt_one.trans_le (Slope.scale_solution hH hv hu.1 hm hu.2.2.1).1
  have h := Slope.envelope_ratios hH hv hu.1 hm hu.2.2.1 he
  have hc : 1/R ≤ (t:ℝ)/T := by
    rw [div_le_div_iff₀ hR' hp,one_mul]
    exact (div_le_iff₀ hR').mp hl
  have hd : 1/R ≤ Y t/Y T := hc.trans (h.2.2.1.trans h.2.2.2)
  rw [div_le_div_iff₀ hR' hT,one_mul,mul_comm] at hd
  have he' : 1 ≤ R*((t:ℝ)/T) := by rw [mul_comm]; exact (div_le_iff₀ hR').mp hc
  have hratio := period_window_factor hH (exponent_room hX') hr hτ
    (div_pos (zero_lt_one.trans_le hm) hp) he'
  refine ⟨hy,hd,(div_le_iff₀ hT).mp ?_⟩
  rw [Real.sqrt_eq_rpow]
  exact h.2.1.trans hratio.2

end Median

/-- A single ramp works for every marked replacement and every allowed translation. -/
theorem markMedianRamps.{w} (rep : MarkReplace.{w}) : MarkMedianRamps.{w} := by
  intro μ _ hμ Ω _ P _ N M hc m₀ v a κ c ha hc' hk' hm
  obtain ⟨D,hD,hd⟩ := rep μ hμ Ω P N M hc m₀ a κ c ha hc' hk' hm
  have hv : ConvexOn ℝ univ v := Track.convex (speed_convex hc .output) m₀
  refine ⟨rampCost D,by linarith [(ramp_cost hD).1],?_⟩
  filter_upwards [hd,base_eventually D,eventually_ge_atTop (2040000:ℝ)] with B hb hA hB
  intro A R q
  have hq : 100 ≤ q := le_trans (by norm_num : (100:ℝ) ≤ 204000)
    (high_power (by linarith : 204000 ≤ B) (j:=10) (by decide))
  have hp : 0 < B := by linarith
  have hδ : 0 < 1/B^4 := by positivity
  obtain ⟨D',hD',hu⟩ := Envelope.markPower Speed.comparison hμ hc m₀ ha hδ (by linarith : 0 < 4*q)
  filter_upwards [hb,range_cutoff v a R,
    (tendsto_rpow_atTop hδ).eventually_ge_atTop (3*A*(4+2*D'))] with X hx ht ht'
  intro T hT K ζ hK hz hz' H hk w hw hh U F E m hmed hl
  subst X
  have ho := range_order hB hK hz hz'
  have hf : AEMeasurable F P := (Median.recordLaw hc hc T (m₀+w)).aemeasurable_fst
  obtain ⟨b,z,r,hr,hs,hl'⟩ := Median.selectLevel (c:=(T:ℝ)*v w)
    ho.valid hv hw ht.time hq ho.big hD' ht' hf hmed
    (hk.2 T ht.time w hw 0) hh hl (hu T ht.time w hw 0)
  have hy := Median.scales hv hB hK hz hz' ht hr
  obtain ⟨h₁,h₂,h₃⟩ := Median.chosenFacts hs hl' hq hr.2.2.1 hy.main hD
  obtain ⟨h₄,h₅⟩ := hx T rfl K ζ hK hz hz' hk w r hr
  have h : Median.Comparisons μ P N M T (m₀+w) D A R b m z q r
      (fun t => heightScale H v a w t r) (fun t => widthScale H v a w t r) :=
    ⟨hc,hD,hA,ho.base_le,hy,h₁,h₄,h₅⟩
  refine ⟨b,z,r,hr,h₂,h₃,h.changed,?_⟩
  intro s l d h₆ h₇ h₈ j hj ht₀ k hk₀
  exact h.moved h₆ h₇ h₈ hj ht₀ hk₀

end TetrominoDeposition.Sh.Link
