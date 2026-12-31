/-
Le Chen. Square bounds for the translated strip differences. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripWeights

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y K : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j : ℤ} {W L : ℕ}

omit [IsProbabilityMeasure μ] in
lemma weighted_sub (hk : Integrable K μ)
    (hx : Measurable X) (hb : ∀ᵐ x ∂μ, |X x| ≤ B)
    (hy : Measurable Y) (hc : ∀ᵐ x ∂μ, |Y x| ≤ C)
    (he : pairing μ (fun x => K x * Y x) X = pairing μ (fun x => K x * Y x) Y) :
    weightedSquare μ K (X-Y) = weightedSquare μ K X - weightedSquare μ K Y := by
  have hp := times_bounded (times_bounded hk hy hc) hx hb
  have h : pairing μ (fun x => K x * Y x) X = weightedSquare μ K Y := by
    rw [he]
    simp only [pairing,weightedSquare,pow_two,mul_assoc]
  let A := fun x => K x * X x ^ 2
  let D := fun x => K x * Y x ^ 2
  let F := fun x => K x * Y x * X x
  calc
    _ = ∫ x, (A x + D x) - (F x + F x) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp only [A,D,F,Pi.sub_apply]; ring
    _ = _ := by
      have ha : Integrable A μ := times_square hk hx hb
      have hd : Integrable D μ := times_square hk hy hc
      have hf : Integrable F μ := hp
      rw [integral_sub (show Integrable (fun x => A x + D x) μ from ha.add hd)
        (show Integrable (fun x => F x + F x) μ from hf.add hf),integral_add ha hd,integral_add hf hf]
      change weightedSquare μ K X + weightedSquare μ K Y -
        (pairing μ (fun x => K x * Y x) X + pairing μ (fun x => K x * Y x) X) = _
      rw [h]
      ring

lemma weighted_read (hi : iIndepFun wholeRow μ)
    (hk : Integrable K μ) (hs : seesRows S K)
    (hx : Measurable X) (hb : ∀ᵐ x ∂μ, |X x| ≤ B) :
    pairing μ (fun x => K x * rowMean μ S X x) (rowMean μ S X) =
      pairing μ (fun x => K x * rowMean μ S X x) X := by
  apply read_product hi hx hb (times_bounded hk (rowMean_meas μ S hx) (rowMean_bound hi S hb))
  intro x y
  simp only [hs x y,rowMean_sees μ S X x y]

end Chord

end TetrominoDeposition.Cell
