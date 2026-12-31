/-
Le Chen. Control physical tilts at a fixed age without a large-age restriction. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureEnvelope

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {t : ℕ} {N : Ω → ℕ} {ν : Gaussian.Law} [IsProbabilityMeasure ν]
  {d : ℝ≥0} {α : unitInterval}

lemma compare_heights {n : Counts} {b : Bits} {s : Time} {U V : Profile ℝ} {z : ℝ}
    (h : good n) (hu : ∀ p ∈ routes n (marks b) 0 s 0, U p.2.1 ≤ V p.2.1 + z) :
    height n b s 0 U ≤ height n b s 0 V + z := by
  obtain ⟨p, hp, he⟩ := (full_max h b s 0 U).1
  have hm := (full_max h b s 0 V).2 (mem_image_of_mem _ hp)
  unfold Endgame.offer at hm he
  linarith only [he, hm, hu p hp]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
lemma Covers.tilt_le (h : Covers P D t N) (hw : Gaussian.Walk ν d) (p : ℝ) :
    ∀ᵐ w ∂P.prod ν, |D.tiltValue t p w| ≤ |D.gain t 0 w| + |p| * N w.1 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.covers,
    Measure.quasiMeasurePreserving_snd.ae hw.1] with w hn hx
  let U : Profile ℝ := fun i => w.2 i + p * i
  let z := |p| * (N w.1 : ℝ)
  have hb (q : Trail) (hq : q ∈ routes (D.N w.1) (marks (D.A w.1)) 0 t 0) :
      |p * (q.2.1 : ℝ)| ≤ z := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn.2.2 q hq) (abs_nonneg _)
  have h₁ := compare_heights (U := U) (V := w.2) (b := D.A w.1) (s := t) (z := z)
    hn.1 (fun q hq => add_le_add le_rfl (abs_le.mp (hb q hq)).2)
  have h₂ := compare_heights (U := w.2) (V := U) (b := D.A w.1) (s := t) (z := z)
    hn.1 (fun q hq => by dsimp [U]; linarith only [(abs_le.mp (hb q hq)).1])
  have hh : |D.tiltValue t p w - D.gain t 0 w| ≤ z := by
    unfold LocalData.tiltValue LocalData.gain
    rw [hx, sub_zero, NNReal.coe_natCast]
    dsimp [U] at h₁ h₂
    exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩
  linarith only [hh, abs_sub_abs_le_abs_sub (D.tiltValue t p w) (D.gain t 0 w)]

lemma Covers.tilt_int (h : Covers P D t N) (hc : MarkedClocks α P D.N D.A)
    (hw : Gaussian.Walk ν d) (hl : LocalBounds P D ν) (p : ℝ) :
    Integrable (D.tiltValue t p) (P.prod ν) := by
  have hi : Integrable (fun w => (N w : ℝ)) P := by
    apply (h.exp 1).mono' ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp h.meas).aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), one_mul]
    change (N w : ℝ) ≤ Real.exp (N w)
    linarith only [Real.add_one_le_exp (N w)]
  have hm : Measurable (D.tiltValue t p) :=
    (height_meas (hc.1.1.comp measurable_fst) (hc.2.1.comp measurable_fst)
      (Measurable.of_eval fun _ => measurable_snd.eval.add measurable_const) t 0).sub
        measurable_const
  refine (((gain_L2 hl t).integrable one_le_two).abs.add
    ((hi.comp_fst ν).const_mul |p|)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [h.tilt_le hw p] with w h'
  exact (Real.norm_eq_abs _).le.trans h'

end TetrominoDeposition.Endgame.Curvature
