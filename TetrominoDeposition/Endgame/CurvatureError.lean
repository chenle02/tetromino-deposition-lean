/-
Le Chen. Use the full gain moment and the exit probability to control clipping. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureClip
public import TetrominoDeposition.Endgame.LocalGain
public import TetrominoDeposition.Endgame.CurvatureDerivative

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {α : unitInterval}

def innerGain (D : LocalData Ω) (t r : ℕ) (w : Ω × Profile ℝ) :=
  limited .start 0 r (D.N w.1) (D.A w.1) t w.2 - ((t : Time) : ℝ) * D.v - w.2 0

def clip (D : LocalData Ω) (t r : ℕ) (w : Ω × Profile ℝ) :=
  max (innerGain D t r w) (-(D.B t * (r / D.width t)))

lemma inner_meas (h : MarkedClocks α P D.N D.A) (t r : ℕ) :
    AEMeasurable (innerGain D t r) (P.prod ν) :=
  ((limited_ae h .start t 0 (Nat.cast_nonneg r)).sub aemeasurable_const).sub
    measurable_snd.eval.aemeasurable

lemma inner_le (h : MarkedClocks α P D.N D.A) (t r : ℕ) :
    ∀ᵐ w ∂P.prod ν, innerGain D t r w ≤ D.gain t 0 w ∧
      (w ∉ D.exits .start t 0 r → innerGain D t r w = D.gain t 0 w) := by
  filter_upwards [good_pair h ν] with w hw
  constructor
  · exact sub_le_sub_right (sub_le_sub_right
      (limited_le hw (Nat.cast_nonneg r)) _) _
  · intro hn
    unfold innerGain LocalData.gain
    rw [limited_eq hw (Nat.cast_nonneg r) hn]

lemma clip_scale {B a M A H : ℝ} (hB : 0 < B) (ha : 0 < a) :
    4 / (B*a)^(2*M) * (A*B^(2*M+2)) + H*a^(-(2*M+2)) * (4*(B*a)^2) =
      4*(A+H) * (B*a^(-M))^2 := by
  rw [Real.mul_rpow hB.le ha.le, Real.rpow_add hB, Real.rpow_neg ha.le,
    Real.rpow_add ha, Real.rpow_two, Real.rpow_two, Real.rpow_neg ha.le,
    mul_comm (2 : ℝ) M, Real.rpow_mul ha.le, Real.rpow_two]
  field_simp

lemma clip_error (h : MarkedClocks α P D.N D.A) (hs : Scales D)
    (hl : LocalBounds P D ν) (M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, D.width t ≤ r →
      Second (P.prod ν) (D.gain t 0 - clip D t r) C
        (D.B t * ((r : ℝ) / D.width t)^(-M)) := by
  obtain ⟨_, _, hb⟩ := hs
  obtain ⟨A, hA, hf⟩ := hl.1 (2*M+2) (by linarith)
  obtain ⟨H, hH, hx⟩ := hl.2.1 (2*M+2) (by positivity)
  refine ⟨4*(A+H), by positivity, ?_⟩
  filter_upwards [hb, hf, hx] with t hB hf' hx' r hr
  have hB' := zero_lt_one.trans_le hB.1
  have hw : 0 < D.width t := sq_pos_of_pos hB'
  let a := (r : ℝ) / D.width t
  have ha : 1 ≤ a := (one_le_div hw).mpr hr
  have ha' := zero_lt_one.trans_le ha
  have ht : (t : Time) ≤ 2 * (t : Time) := by rw [two_mul]; exact le_add_of_nonneg_right bot_le
  have hg := hf' t ht 0
  have he := hx' t ht 0 a ha
  rw [show a * D.width t = r from div_mul_cancel₀ _ hw.ne'] at he
  have hi := inner_meas (ν := ν) h t r
  obtain ⟨hint, hcost⟩ := clip_integral (by positivity : 0 < 2*M)
    (mul_pos hB' ha') hg.1 hi hg.2.1 (inner_le h t r)
  refine ⟨(memLp_two_iff_integrable_sq
    (hg.1.sub (hi.max aemeasurable_const)).aestronglyMeasurable).mpr hint, ?_⟩
  exact hcost.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hg.2.2 (by positivity))
    (mul_le_mul_of_nonneg_right he (by positivity))).trans_eq (clip_scale hB' ha'))

end TetrominoDeposition.Endgame.Curvature
