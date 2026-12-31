/-
Le Chen. Removing exits from a finite comparison on the line. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong.
-/
module

public import TetrominoDeposition.Cell.RareMoments
public import TetrominoDeposition.Cell.ShiftedMoments
public import TetrominoDeposition.Cell.ExitProbability

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {n : Counts} {B : Bits} {t : Time} {i j y : ℤ} {p : Race}
  {u a b : ℝ} {w : List Launch} {q k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

lemma exit_moments (h : MarkedClocks α P N M) (t : Time) (hy : 1 ≤ y) (u : ℝ) (k : ℕ) :
    let E := fun q b => exitSet (runPair y u b) t N M q
    let D := fun q b ω => boxGain y u b t q (N ω) (M ω)
    (∀ q b, Integrable (fun ω => D q b ω ^ k) P) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ b : ℝ, (∫ ω in E q b, D q b ω ^ k ∂P) < ε := by
  have hi q b := (gain_moment h t hy u b q k).1
  refine ⟨hi,rare_uniform (S:=someExit y u t N M)
    (E:=fun q b => exitSet (runPair y u b) t N M q) (C:=∫ ω, fullPrice (y+1) u 0 t (N ω) (M ω) ^ (k*2) ∂P)
    hi ?_ ?_ (fun _ b _ hb => ⟨b,hb⟩) (exit_prob h t y u)⟩
  · intro q b
    simpa only [pow_mul] using (gain_moment h t hy u b q (k*2)).1
  · intro q b
    simpa only [pow_mul] using (gain_moment h t hy u b q (k*2)).2

lemma gain_loss (h : MarkedClocks α P N M) (t : Time) (hy : 1 ≤ y) (u b : ℝ) :
    Tendsto (fun q => ∫ ω in exitSet (runPair y u b) t N M q,
      boxGain y u b t q (N ω) (M ω) ∂P) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ ha => Eventually.of_forall fun q =>
    ha.trans_le (integral_nonneg ((box_gain_avg h t hy u b).1 q).2),?_⟩
  intro ε hε
  filter_upwards [(exit_moments h t hy u 1).2 ε hε] with q hq
  simpa only [pow_one] using hq b

omit [MeasurableSpace Ω] in
lemma safe_difference (N : Ω → Counts) (M : Ω → Bits) (t : Time)
    (q : ℕ) (y : ℤ) (u b : ℝ) (ω : Ω) :
    safeGain y u b t q (N ω) (M ω) = boxGain y u b t q (N ω) (M ω) -
      (exitSet (runPair y u b) t N M q).indicator
        (fun x => boxGain y u b t q (N x) (M x)) ω := by
  by_cases he : exits (runPair y u b) t q (N ω) (M ω)
  · simp only [safeGain,ite_eq_left he,indicator_of_mem
      (show ω ∈ exitSet (runPair y u b) t N M q from he),sub_self]
  · have hi := not_not.mp (show ¬ ¬ inside (-q : ℤ) (2*q+2) (runPair y u b)
        (packet t q (N ω) (M ω)) from he)
    simp only [safeGain,ite_eq_right he,indicator_of_notMem
      (show ω ∉ exitSet (runPair y u b) t N M q from he),sub_zero]
    unfold boxGain gain
    rw [← moved_inside hi]
    rfl

end Competition

end TetrominoDeposition.Cell
