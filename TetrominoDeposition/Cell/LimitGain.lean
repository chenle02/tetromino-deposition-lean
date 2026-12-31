/-
Le Chen. The expected gain from increasing the separation by one. Book, Chapters 13 and 14.
As credited in Chapter 13, the idea of competing sources came from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.PairedAverages
public import TetrominoDeposition.Cell.GainWord

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology

variable {n : Counts} {Y : Pair} {h : Profile ℝ} {p : Race}
  {i j y d : ℤ} {u a b r : ℝ} {t : Time} {B : Bits} {J : List Key}
  {Λ Γ : Finset ℤ} {w W : List Letter}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
lemma box_gain_avg (h : MarkedClocks α P N M) (t : Time) (hy : 1 ≤ y) (u b : ℝ) :
    let D := fun q ω => boxGain y u b t q (N ω) (M ω)
    (∀ q, Integrable (D q) P ∧ ∀ ω, 0 ≤ D q ω) ∧
      Tendsto (fun q => ∫ ω, D q ω ∂P) atTop
        (𝓝 (hinge P N M t (y+1) u b - hinge P N M t y u b)) := by
  obtain ⟨hi,hf⟩ := shifted_avg h t y u b
  obtain ⟨hj,hg⟩ := base_avg h t y u b
  refine ⟨fun q => ⟨(hi q).sub (hj q),fun _ => gain_nonneg hy _ _ _ _ _⟩,?_⟩
  have he := hf.sub hg
  rw [mean_price h,mean_price h,add_sub_add_left_eq_sub] at he
  exact he.congr' (Eventually.of_forall fun q => (integral_sub (hi q) (hj q)).symm)

lemma hinge_increasing (h : MarkedClocks α P N M) (t : Time) (hy : 1 ≤ y) (u b : ℝ) :
    hinge P N M t y u b ≤ hinge P N M t (y+1) u b := by
  obtain ⟨hi,he⟩ := box_gain_avg h t hy u b
  exact sub_nonneg.mp (ge_of_tendsto he (Eventually.of_forall fun q =>
    integral_nonneg (hi q).2))

end Competition

end TetrominoDeposition.Cell
