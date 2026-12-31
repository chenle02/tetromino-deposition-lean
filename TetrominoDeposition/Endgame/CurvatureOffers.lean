/-
Le Chen. Integrate the two choices before changing slope. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvaturePrice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {α : unitInterval}
  {d : ℝ≥0} {t r : ℕ}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
lemma ramp_center (hw : Gaussian.Walk ν d) (D : LocalData Ω) (t r : ℕ) :
    (fun w => rampValue D t r w 0) =ᵐ[P.prod ν] D.gain t 0 := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hw.1] with w hw'
  simp only [rampValue, shift_zero, LocalData.gain, NNReal.coe_natCast, hw', sub_zero]

lemma ramp_int (hw : Gaussian.Walk ν d) (hc : MarkedClocks α P D.N D.A)
    (hl : LocalBounds P D ν) (t r : ℕ) (p : ℝ) :
    Integrable (fun w => rampValue D t r w p) (P.prod ν) := by
  have hi := ((gain_L2 hl t).integrable one_le_two).congr
    (ramp_center (P := P) hw D t r).symm
  refine (hi.norm.add (integrable_const (|p| * (r:ℝ)))).mono'
    (ramp_meas hc t r p).aestronglyMeasurable ?_
  filter_upwards [good_pair hc ν] with w hn
  simp only [rampValue, shift_zero, Real.norm_eq_abs, Pi.add_apply]
  have h₁ := ramp_cap (s := t) (b := D.A w.1) (r := r) hn w.2 p
  have h₂ := ramp_cap (s := t) (b := D.A w.1) (r := r) hn (shifted r p w.2) (-p)
  rw [shift_add,add_neg_cancel,shift_zero,abs_neg] at h₂
  have h₃ := le_abs_self (height (D.N w.1) (D.A w.1) t 0 w.2 - (t:ℝ)*D.v)
  have h₄ := neg_le_abs (height (D.N w.1) (D.A w.1) t 0 w.2 - (t:ℝ)*D.v)
  exact abs_le.mpr ⟨by linarith only [h₂,h₄], by linarith only [h₁,h₃]⟩

/-- For a fixed output neither the direction nor its realized reward
is chosen using the Gaussian walk. Integrate the coordinate for the
given start first, then average over both clocks and the common coin. -/
lemma offer_mean (hw : Gaussian.Walk ν d) (hc : MarkedClocks α P D.N D.A)
    (hl : LocalBounds P D ν) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c H p : ℝ} (hc' : 0 < c) (hb : 0 < D.B t) (hH : 0 < H)
    (hr : 4*H/c^2 * D.width t ≤ (r:ℝ)) (hp : |p| = H / D.B t)
    {Z Q : Ω × ℝ → ℤ}
    (hq : ∀ᵐ w ∂P.prod μ, Q w ∈ weightsAt (D.N w.1) (marks (D.A w.1)) 0 t (Z w) 0)
    (hz : Integrable (fun w => (Z w : ℝ)) (P.prod μ))
    (he : Integrable (fun w => price c (D.B t) (t*D.v) (Z w) (Q w)) (P.prod μ)) :
    p * (∫ w, (Z w:ℝ) ∂P.prod μ) -
      ((1+1/c)*D.B t) * (∫ w, price c (D.B t) (t*D.v) (Z w) (Q w) ∂P.prod μ) ≤
      ∫ w, rampValue D t r w p ∂P.prod ν := by
  have hi := ramp_int hw hc hl t r p
  let G := fun ω => ∫ X, rampValue D t r (ω,X) p ∂ν
  rw [integral_prod _ hi, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hz.const_mul p) (he.const_mul _)]
  have hG : (∫ w, G w.1 ∂P.prod μ) = ∫ ω, G ω ∂P := by
    rw [integral_fun_fst G,probReal_univ,one_smul]
  refine le_trans ?_ hG.le
  apply integral_mono_ae ((hz.const_mul p).sub (he.const_mul _)) (hi.integral_prod_left.comp_fst μ)
  filter_upwards [hq, Measure.quasiMeasurePreserving_fst.ae
    (depth_and_good (cell_inputs hc).1).2,
    Measure.quasiMeasurePreserving_fst.ae hi.prod_right_ae] with w hq' hn hi'
  obtain ⟨hiZ,hZ⟩ := Gaussian.walk_mean hw (Z w)
  let y := p * Z w - ((1+1/c)*D.B t)*price c (D.B t) (t*D.v) (Z w) (Q w)
  have h := integral_mono (hiZ.add (integrable_const y)) hi'
    (ramp_offer hn hq' hc' hb hH hr hp)
  simp only [Pi.add_apply] at h
  rw [integral_add hiZ (integrable_const y), hZ, zero_add,
    integral_const, probReal_univ, one_smul] at h
  exact h

end TetrominoDeposition.Endgame.Curvature
