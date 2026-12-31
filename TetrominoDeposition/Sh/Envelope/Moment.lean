/-
Le Chen. P:sh-chord, A2-ENV. The A1 scale estimates give the truncated moments. Uses the
median and second-moment bounds of Cell.SmallSetMomentClosure. The tail and scale comparison
below adapt Cell.Chord.envelope_tail and scale_min. Book, Chapter 20. Physical time and
centred tilt.
-/
module

public import TetrominoDeposition.Sh.EnvelopeTarget
public import TetrominoDeposition.Cell.SmallSetMomentClosure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Envelope

open Graphical Cell Cell.Chord

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → ℝ} {q π p t k r a b S C x y : ℝ}

variable {H : TailParameters} {v : ℝ → ℝ} {w s : ℝ}

lemma power (hA : SlopeScales) (hH : H.Valid) (hv : ConvexOn ℝ univ v)
    (ha : 0 < a) (hw : |w| < a) (hs : 1 ≤ s)
    (hq : 8 ≤ q) (ht : admits P X H v a w s q) (hr : 1 ≤ r) :
    powerTail P X q (r^(-q)) (heightScale H v a w s r) := by
  obtain ⟨_,h₁,_,_,_,_,_,h₂⟩ := hA H hH v hv a w ha hw s r hs hr
  intro k hk
  have hp := mul_pos (zero_lt_one.trans_le hk) (zero_lt_one.trans_le h₁)
  have hε : H.ε ≤ 1/2 := by linarith [hH.hδ,hH.room]
  refine ((ht _ hp).trans (h₂ k q hk (by linarith))).trans ?_
  have hl := zero_lt_one.trans_le hr
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk (by nlinarith))
    (Real.rpow_nonneg hl.le _)

end TetrominoDeposition.Sh.Link.Envelope

namespace TetrominoDeposition.Sh.Link

open Graphical Cell Cell.Chord

/-- The tail and multiplier clauses of A1 suffice even for non-even speeds. -/
theorem slopeMoment.{u} (hA : SlopeScales) : SlopeMoment.{u} := by
  intro H hH v hv a w s q ha hw hs hq Ω _ P _ X hx ht
  have h₁ := Envelope.power hA hH hv ha hw hs hq ht (r:=1) le_rfl
  rw [Real.one_rpow] at h₁
  have hh := under_half hq h₁
  obtain ⟨_,hS,_,_,_,hmul,_⟩ := hA H hH v hv a w ha hw s 1 hs le_rfl
  have hu := zero_lt_one.trans_le hS
  refine ⟨median_exists hx hh,?_⟩
  intro b hb
  have hm : |b| ≤ 2*heightScale H v a w s 1 := by
    rcases hb with rfl|hb
    · rw [abs_zero]
      positivity
    exact median_near hh hb
  refine ⟨hm,?_,?_⟩
  · have hf := (move_square h₁ hq one_pos hu hx univ (by simp) hm).1
    simpa using hf
  intro r hr S π A
  have hp := zero_lt_one.trans_le hr
  have hd : 0 < S := zero_lt_one.trans_le (hA H hH v hv a w ha hw s r hs hr).2.1
  have hrS := (hmul r hr).1
  rw [mul_one] at hrS
  have hmin := (le_mul_of_one_le_left hu.le hr).trans hrS
  exact any_square (Envelope.power hA hH hv ha hw hs hq ht hr) hq
    (Real.rpow_pos_of_pos hp _) hd hx
    (hm.trans (mul_le_mul_of_nonneg_left hmin (by norm_num))) A

end TetrominoDeposition.Sh.Link
