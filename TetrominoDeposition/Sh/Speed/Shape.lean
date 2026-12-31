/-
Le Chen. P:sh-chord, Chapter 20. Mean reaches and the speed bounds.
-/
module

public import TetrominoDeposition.Sh.Speed.Extremes

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Speed

open Graphical Cell
universe w
variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]

lemma outward_mean (hr : ChordReachLaw.{w}) (hc : 0 < chordClock μ) (h : Inputs μ P N B)
    (a : ℝ) (t : Time) :
    let X := fun ω => (outward a (N ω) (B ω) t 0 : ℝ)
    Integrable X P ∧ (∫ ω, X ω ∂P) = chordClock μ * (t : ℝ) := by
  have hm : outward a ∈ ({chordRight, chordLeft} :
      Set (Counts → Marks → Time → ℤ → ℕ)) := by
    unfold outward
    split <;> simp
  have ht : chordTime μ (chordClock μ * (t : ℝ)) = t := by
    rw [chordTime, mul_div_cancel_left₀ _ hc.ne', Real.toNNReal_coe]
  have he := (hr.2 μ hc Ω P N B h _ (mul_nonneg hc.le t.coe_nonneg) 0 _ hm).2
  rw [ht] at he
  exact he

lemma speed_change (hr : ChordReachLaw.{w}) (hc : 0 < chordClock μ) (h : Inputs μ P N B)
    (u v : ℝ) : chordSpeed μ P N B u - chordSpeed μ P N B v ≤ |u-v| := by
  unfold chordSpeed velocity
  rw [← sub_div, div_le_iff₀ hc, sub_le_iff_le_add']
  by_contra! he
  obtain ⟨t, _, ht⟩ := speed_witness he
  obtain ⟨hi, hm⟩ := outward_mean hr hc h (u-v) t
  have hb := integral_mono_ae (fromZero_int h .output u 0 t)
    ((fromZero_int h .output v 0 t).add (hi.const_mul |u-v|))
    ((search_event h.1).mono fun ω hw => tilt_change hr hw.1 hw.2 (B ω) t u v)
  simp only [Pi.add_apply] at hb
  rw [integral_add (fromZero_int h .output v 0 t) (hi.const_mul _),
    integral_const_mul, hm] at hb
  linarith only [ht,hb,mean_below_speed h .output v 0 t]

lemma speed_lower (hr : ChordReachLaw.{w}) (hc : 0 < chordClock μ) (h : Inputs μ P N B)
    (u : ℝ) : |u| - 96 * Real.exp 1 / chordClock μ ≤ chordSpeed μ P N B u := by
  obtain ⟨hi,hm⟩ := outward_mean hr hc h u 1
  have hd := (full_depth h.1 0 (initialWindow 1) .output).2.2
  have hb := integral_mono_ae (hi.const_mul |u|)
    ((fromZero_int h .output u 0 1).add (hd.1.const_mul 4))
    ((search_event h.1).mono fun ω hw => extreme_reward hr hw.1 hw.2 (B ω) 1 u)
  simp only [Pi.add_apply] at hb
  rw [integral_const_mul, hm, integral_add (fromZero_int h .output u 0 1)
    (hd.1.const_mul _), integral_const_mul] at hb
  have ha := hd.2.1
  have hu := mean_below_speed h .output u 0 1
  simp only [initialWindow, NNReal.coe_zero, NNReal.coe_one, sub_zero, mul_one] at ha hb hu
  unfold chordSpeed velocity
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hc]
  linarith only [ha,hb,hu]

lemma sharp_shape (hr : ChordReachLaw.{w}) : ChordSpeedShape.{w} := by
  intro μ _ hc Ω _ P _ N B h g
  constructor
  · have he := (speed_convex h .output).smul (inv_nonneg.mpr hc.le)
    change ConvexOn ℝ univ (fun x => lineSpeed P N B .output x / chordClock μ)
    simpa only [smul_eq_mul, div_eq_inv_mul] using he
  intro u v
  have he := speed_change hr hc h v u
  rw [abs_sub_comm] at he
  exact abs_le.mpr ⟨by unfold g; linarith only [he], speed_change hr hc h u v⟩

theorem speedFromReach : SpeedFromReach.{w} := by
  intro hr
  refine ⟨sharp_shape hr, ?_⟩
  intro μ _ hc Ω _ P _ N B h g D
  obtain ⟨hl,hu⟩ := speed_bounds h .output 0
  rw [abs_zero, add_zero, mul_one] at hu
  refine ⟨div_nonneg (zero_le_one.trans hl) hc.le, div_le_div_of_nonneg_right hu hc.le, ?_⟩
  intro u
  have he := speed_change hr hc h u 0
  rw [sub_zero, sub_le_iff_le_add'] at he
  exact ⟨speed_lower hr hc h u,he⟩

end TetrominoDeposition.Sh.Speed
