/-
Le Chen. P:sh-chord. Rescale both boundary derivatives and the two quadratic growth
constants. Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Centring.Mean
public import TetrominoDeposition.Sh.Speed.Shape
public import TetrominoDeposition.Sh.ReachProof

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Centring.Saving

open Graphical Cell Cell.Chord

universe w

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {a c o κ : ℝ}

lemma rescale_margin {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (h : Margin f a κ c) :
    Margin (fun x => r*f x) a (r*κ) (r*c) := by
  have hl (x : ℝ) : leftRate (fun y => r*f y) x = r*leftRate f x :=
    derivWithin_const_mul_field r
  have hm (x : ℝ) : mirrorRate (fun y => r*f y) x = r*mirrorRate f x :=
    derivWithin_const_mul_field r
  refine ⟨(hl a).trans_le (mul_le_mul_of_nonneg_left h.right hr.le),
    (hm a).trans_le (mul_le_mul_of_nonneg_left h.left hr.le),?_,?_⟩
  · intro x hx
    rw [hl,hl,mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (h.right_grows x hx) hr.le
  · intro x hx
    rw [hm,hm,mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (h.left_grows x hx) hr.le

/-- The normalized shape supplies a physical margin leaving room on both
sides of the original tilt zero. -/
lemma physical_margin (hμ : 0 < chordClock μ) (h : Inputs μ P N B)
    {z ω : ℝ} (hg : ChordSecants (chordSpeed μ P N B) z ω) :
    ∃ o a κ c : ℝ, |o|+ω*z/16 ≤ a ∧ 0 < a ∧ 0 < c ∧ κ < chordClock μ ∧
      Margin (centred (velocity P N B) o) a κ c := by
  have ⟨shape,growth⟩ := Speed.speedFromReach.{w} chordReachLaw
  obtain ⟨hv,hl⟩ := shape μ hμ Ω P N B h
  obtain ⟨hn,hu,hg'⟩ := growth μ hμ Ω P N B h
  obtain ⟨_,c,hc,hm⟩ := slopeInterval.1 (96*Real.exp 1/chordClock μ) z ω (by positivity)
  obtain ⟨o,a,ha,_,hs⟩ := hm _ hv hl hn hu (fun u => (hg' u).1) hg
  have hz := hg.1
  have hw := hg.2.1
  refine ⟨o,a,_,_,ha,lt_of_lt_of_le (by positivity) ha,mul_pos hμ hc,
    mul_lt_of_lt_one_right hμ (show 1-ω/2 < 1 by linarith only [hw]),?_⟩
  have he : centred (velocity P N B) o =
      fun x => chordClock μ * centred (chordSpeed μ P N B) o x := by
    ext x
    exact (mul_div_cancel₀ _ hμ.ne').symm
  rw [he]
  exact rescale_margin hμ hs

end TetrominoDeposition.Sh.Link.Centring.Saving
