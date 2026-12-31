/-
Le Chen. P:sh-chord U3, Chapter 20. The normalized speed is common to all realizations of the
jar. Use two failed supporting inequalities and convexity to get secants at one common
distance. The score reader argument generalizes the bits case of Cell/VelocityLaw.lean to
arbitrary marks.
-/
module

public import TetrominoDeposition.Sh.ChordTarget
public import TetrominoDeposition.LineVariance.LineModelProof
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.Cell.SpeedConvex

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Sh.ChordVariance

open Graphical

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {N : Ω → Counts} {B : Ω → Marks} {N' : Ω' → Counts} {B' : Ω' → Marks}
  {μ : Measure Mark}

/-- A measurable reader of the score at the origin on the joint input space. -/
def reader (u : ℝ) (t : Time) (r : Counts × Marks) : ℝ :=
  (Cell.readScores r 0 (Cell.initialWindow t) .output u).1

theorem reader_ae (h : Inputs μ P N B) (u : ℝ) (t : Time) :
    Cell.scoreFromZero N B .output u 0 t =ᵐ[P] (reader u t ∘ fun ω => (N ω, B ω)) := by
  filter_upwards [Cell.search_event h.1] with ω hω
  simp only [reader, Function.comp_apply, Cell.scores_eq hω.1 hω.2]
  rfl

/-- The entire speed function agrees, with no restriction on the tilt. -/
theorem same_speed (h : Inputs μ P N B) (h' : Inputs μ P' N' B') :
    chordSpeed μ P N B = chordSpeed μ P' N' B' := by
  funext u
  have key (t : Time) :
      (∫ ω, Cell.scoreFromZero N B .output u 0 t ω ∂P) =
        ∫ ω, Cell.scoreFromZero N' B' .output u 0 t ω ∂P' := by
    have hm : Measurable (reader u t) := Cell.scores_meas.eval.eval.eval.eval.fst
    rw [integral_congr_ae (reader_ae h u t), integral_congr_ae (reader_ae h' u t)]
    exact ((LineVariance.inputs_law h h').comp hm).integral_eq
  simp only [chordSpeed, Cell.velocity, Cell.lineSpeed, key]

theorem convex_speed [IsProbabilityMeasure μ] (hμ : 0 < chordClock μ) (h : Inputs μ P N B) :
    ConvexOn ℝ univ (chordSpeed μ P N B) := by
  have hc := ConvexOn.smul (inv_nonneg.mpr hμ.le) (Cell.speed_convex h .output)
  unfold chordSpeed
  simpa only [Cell.velocity, smul_eq_mul, div_eq_inv_mul] using hc

variable {g : ℝ → ℝ}

/-- A strict bound at x persists along the segment from zero to x. -/
theorem shorten (hc : ConvexOn ℝ univ g) {x a z : ℝ} (hz : 0 < z) (ha : z ≤ a)
    (hx : g x < g 0 + a) : g (z / a * x) < g 0 + z := by
  have hpos := hz.trans_le ha
  have ht := div_pos hz hpos
  have ht' : z / a ≤ 1 := (div_le_one hpos).mpr ha
  have h := hc.2 (mem_univ x) (mem_univ 0) ht.le (sub_nonneg.mpr ht')
    (show z/a + (1-z/a) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at h
  have hh := mul_lt_mul_of_pos_left hx ht
  linarith [div_mul_cancel₀ z hpos.ne']

/-- An interior supporting slope forces the failed inequalities for
+1 and −1 to occur on opposite sides of zero. -/
theorem secants (hc : ConvexOn ℝ univ g)
    (inner : ∃ p : ℝ, -1 < p ∧ p < 1 ∧ IsChordSlope g p)
    (hr : ¬ IsChordSlope g 1) (hl : ¬ IsChordSlope g (-1)) :
    ∃ z ω : ℝ, ChordSecants g z ω := by
  obtain ⟨p, hp, hp', h⟩ := inner
  obtain ⟨a, ha⟩ := not_forall.mp hr
  obtain ⟨b, hb⟩ := not_forall.mp hl
  have ha' := lt_of_not_ge ha
  have hb' := lt_of_not_ge hb
  have ha0 : 0 < a := by
    by_contra! hn
    linarith [h a, mul_le_mul_of_nonpos_right hp'.le hn]
  have hb0 : 0 < -b := by
    by_contra! hn
    linarith [h b, mul_le_mul_of_nonneg_right hp.le (show 0 ≤ b by linarith)]
  let z := min a (-b)
  have hz : 0 < z := lt_min ha0 hb0
  have h₁ := shorten hc hz (min_le_left a (-b)) (x := a) (by linarith)
  have h₂ := shorten hc hz (min_le_right a (-b)) (x := b) (by linarith)
  rw [div_mul_cancel₀ z ha0.ne'] at h₁
  rw [show z / -b * b = -z by
    linarith [div_mul_cancel₀ z hb0.ne']] at h₂
  let gap := g 0 + z - max (g z) (g (-z))
  have hg : 0 < gap := sub_pos.mpr (max_lt h₁ h₂)
  let ω := min (1/2 : ℝ) (gap / z)
  have hω : 0 < ω := lt_min (by norm_num) (div_pos hg hz)
  have hω' : ω < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hm : ω * z ≤ gap := (le_div_iff₀ hz).mp (min_le_right _ _)
  refine ⟨z, ω, hz, hω, hω', ?_⟩
  unfold gap at hm
  linarith

end TetrominoDeposition.Sh.ChordVariance
