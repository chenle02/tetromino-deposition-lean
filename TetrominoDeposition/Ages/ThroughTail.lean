/-
Le Chen. Both tails for every shorter duration including a zero remainder. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.CutMoment
public import TetrominoDeposition.Ages.GradientAverageLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C u T t r p z γ M L θ cap H k K B P D ξ l R m A : ℝ} {n : ℕ}

lemma through_tail (h : LineInput.{v}) (hk : X.KernelInput)
    (ht : X.Tails k K u t l D ξ) (hp : p ∈ Icc 0 t) (hl : 0 < l) (hD : 0 < D)
    (z : ℝ) (hz : 1 ≤ z) :
    X.law.real {ω | z*D < |X.score 0 p u 0 ω - p*X.speed u|} ≤
      2*K*Real.exp (-k*z) := by
  have hm : MeasurableSet {x : ℝ | z*D < |x-p*X.speed u|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have he : X.law.real {ω | z*D < |X.score (t-p) p u 0 ω - p*X.speed u|} =
      X.law.real {ω | z*D < |X.score 0 p u 0 ω - p*X.speed u|} :=
    congrArg ENNReal.toReal ((X.score_law h (t-p) p u 0).measure_mem_eq hm)
  obtain ⟨hu,hd⟩ := ht t le_rfl z hz
  have hu' := hu 0 0 le_rfl (by rw [sub_self]; exact (div_pos hD hl).le)
  rw [← he,mul_assoc,two_mul]
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add hu' (hd p hp)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hω hb
  change z*D < |X.score (t-p) p u 0 ω - p*X.speed u| at hb
  rcases le_total 0 (X.score (t-p) p u 0 ω - p*X.speed u) with ha|ha
  · rw [abs_of_nonneg ha] at hb
    obtain ⟨x,hx⟩ := score_winner (X := X) hω.1 hω.2 (t-p) p u 0
    exact Or.inl ⟨p,hp,0,⟨le_rfl,le_rfl⟩,x,_,hx,hb.trans_le
      (le_add_of_nonneg_right (mul_nonneg (half_pos hl).le (abs_nonneg _)))⟩
  rw [abs_of_nonpos ha,neg_sub] at hb
  exact Or.inr hb

end Diagram

end TetrominoDeposition.Ages
