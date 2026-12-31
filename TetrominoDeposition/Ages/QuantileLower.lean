/-
Le Chen. A simultaneous upper threshold and central first moment bound. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.QuantilePair
public import TetrominoDeposition.Ages.SlabSuffix
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
  {a c C u p l δ η r H : ℝ}

lemma test_central_tail (ht : X.TestAt η u r l H) (hp : p ∈ Icc 0 r)
    (hi : Integrable (X.score 0 p u 0) X.law) (hH : 0 < H) (hδ : 0 < δ) :
    X.law.real {ω | H/δ ≤ |X.score 0 p u 0 ω - p * X.speed u|} ≤ δ := by
  have hf : Integrable (fun ω => |X.score 0 p u 0 ω - p * X.speed u|) X.law :=
    (hi.sub (integrable_const _)).abs
  apply le_of_mul_le_mul_left _ (div_pos hH hδ)
  rw [div_mul_cancel₀ _ hδ.ne']
  exact (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) hf _).trans (ht.1 p hp)

/-- Outside three exceptional events both tilted upper bounds and a central
lower bound hold. The midpoint inequality then bounds their sum from below. -/
lemma centreQuant_sum_lower_of_ae (hq : X.Quantiles a) (ht : X.TestAt η u r l H)
    (hu : |u| ≤ a) (hl : l ∈ Ioc 0 1) (hp : p ∈ Icc 0 r) (hH : 0 < H)
    (hδ : δ ∈ Ioo 0 1) (hd : 3*δ < 1) (hi : Integrable (X.score 0 p u 0) X.law)
    (hmid : ∀ᵐ ω ∂X.law, 2 * X.score 0 p u 0 ω ≤
      X.score 0 p (u+l) 0 ω + X.score 0 p (u-l) 0 ω) :
    -2 * (H/δ) ≤ X.centreQuant u p (u+l) δ + X.centreQuant u p (u-l) δ := by
  obtain ⟨hp', hm'⟩ := quantile_slopes hu hl
  let A := {ω | X.centreQuant u p (u+l) δ < X.score 0 p (u+l) 0 ω - p * X.speed u}
  let B := {ω | X.centreQuant u p (u-l) δ < X.score 0 p (u-l) 0 ω - p * X.speed u}
  let E := {ω | H/δ ≤ |X.score 0 p u 0 ω - p * X.speed u|}
  have hab : X.law.real (A ∪ B) ≤ δ + δ :=
    (measureReal_union_le _ _).trans (add_le_add
      (X.centreQuant_upper hq hp' hδ hp.1 u) (X.centreQuant_upper hq hm' hδ hp.1 u))
  have ht' : X.law.real (A ∪ B ∪ E) ≤ δ + δ + δ :=
    (measureReal_union_le _ _).trans (add_le_add hab (X.test_central_tail ht hp hi hH hδ.1))
  by_contra! h
  have hfull : A ∪ B ∪ E =ᵐ[X.law] univ := by
    filter_upwards [hmid] with ω hω
    refine iff_of_true ?_ (mem_univ ω)
    by_contra he
    simp only [A, B, E, mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at he
    linarith only [hω, he.1.1, he.1.2, (abs_lt.mp he.2).1, h]
  rw [measureReal_def, measure_congr hfull, measure_univ, ENNReal.toReal_one] at ht'
  linarith only [ht', hd]

lemma centreQuant_sum_lower (hk : X.KernelInput) (hq : X.Quantiles a)
    (hb : X.ScoreBounds a c C) (ht : X.TestAt η u r l H)
    (hu : |u| ≤ a) (hl : l ∈ Ioc 0 1) (hp : p ∈ Icc 0 r) (hH : 0 < H)
    (hδ : δ ∈ Ioo 0 1) (hd : 3*δ < 1) :
    -2 * (H/δ) ≤ X.centreQuant u p (u+l) δ + X.centreQuant u p (u-l) δ := by
  have hi := ((hb.1 u (by linarith only [hu])).1 p hp.1).1
  refine X.centreQuant_sum_lower_of_ae hq ht hu hl hp hH hδ hd hi ?_
  filter_upwards [hk.1] with ω hω
  exact score_midpoint (X := X) hω.1 hω.2 0 p u l 0

end TetrominoDeposition.Ages.Diagram
