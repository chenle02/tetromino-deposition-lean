/-
Le Chen. Remove the mean increment on an arbitrary finite interval. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureProjection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0}

/-- Signed length of overlap of the walk from 0 to i with [a,b]. -/
def overlap (a b i : ℤ) : ℝ :=
  ((min b (max a i) - min b (max a 0) : ℤ) : ℝ)

@[simp] lemma overlap_zero (a b : ℤ) : overlap a b 0 = 0 := by simp [overlap]

lemma overlap_step (a b i : ℤ) : overlap a b (i+1) - overlap a b i =
    if i ∈ Finset.Ico a b then (1 : ℝ) else 0 := by
  unfold overlap
  rw [← Int.cast_sub]
  split
  · rename_i h
    rw [Finset.mem_Ico] at h
    exact_mod_cast (show (min b (max a (i+1)) - min b (max a 0)) -
      (min b (max a i) - min b (max a 0)) = 1 by omega)
  · rename_i h
    rw [Finset.mem_Ico] at h
    exact_mod_cast (show (min b (max a (i+1)) - min b (max a 0)) -
      (min b (max a i) - min b (max a 0)) = 0 by omega)

lemma overlap_symm {r : ℕ} {i : ℤ} (hi : |i| ≤ (r : ℤ)) :
    overlap (-r) r i = (i : ℝ) := by
  rw [abs_le] at hi
  unfold overlap
  congr 1
  omega

def piece (a b : ℤ) (X : Profile ℝ) := X b - X a

def restore (a b : ℤ) (Y : Profile ℝ) (z : ℝ) : Profile ℝ :=
  fun i => Y i + (z / ((b-a).toNat : ℝ)) * overlap a b i

def residual (a b : ℤ) (X : Profile ℝ) : Profile ℝ :=
  restore a b X (-piece a b X)

lemma piece_meas (a b : ℤ) : Measurable (piece a b) :=
  (measurable_pi_apply b).sub (measurable_pi_apply a)

lemma restore_meas (a b : ℤ) :
    Measurable (fun p : Profile ℝ × ℝ => restore a b p.1 p.2) :=
  Measurable.of_eval fun _ => measurable_fst.eval.add
    ((measurable_snd.div_const _).mul measurable_const)

lemma residual_meas (a b : ℤ) : Measurable (residual a b) :=
  (restore_meas a b).comp (measurable_id.prodMk (piece_meas a b).neg)

lemma restore_eq (a b : ℤ) (X : Profile ℝ) :
    restore a b (residual a b X) (piece a b X) = X := by
  funext i
  unfold residual restore
  ring

lemma pin_stepRecord {X : Profile ℝ} (h : X 0 = 0) :
    Gaussian.pinSteps (Gaussian.stepRecord X) = X := by
  funext i
  unfold Gaussian.pinSteps
  rcases le_total 0 i with hi | hi
  · rw [Finset.Ico_eq_empty_of_le hi, Finset.sum_empty, Gaussian.walk_segment_sum X 0 i hi, h]
    ring
  · rw [Finset.Ico_eq_empty_of_le hi, Finset.sum_empty, Gaussian.walk_segment_sum X i 0 hi, h]
    ring

lemma total_piece {a b : ℤ} (hab : a ≤ b) :
    total (Finset.Ico a b) = piece a b := by
  funext X
  rw [total, Finset.sum_apply]
  exact Gaussian.walk_segment_sum X a b hab

lemma record_residual {a b : ℤ} (hab : a ≤ b) (X : Profile ℝ) :
    Gaussian.stepRecord (residual a b X) = fun i => rest (Finset.Ico a b) i X := by
  funext i
  rw [rest, total_piece hab, coeff, Int.card_Ico]
  unfold step Gaussian.stepRecord residual restore
  have he := overlap_step a b i
  rw [show overlap a b (i+1) = overlap a b i + (if i ∈ Finset.Ico a b then (1:ℝ) else 0)
    from by linarith]
  split <;> ring

lemma project_walk (hw : Gaussian.Walk ν d) {a b : ℤ} (hab : a ≤ b) :
    IndepFun (residual a b) (piece a b) ν := by
  have hi := projection hw (Finset.Ico a b)
  rw [total_piece hab] at hi
  refine (hi.comp Gaussian.pinSteps_meas measurable_id).congr ?_ EventuallyEq.rfl
  filter_upwards [hw.1] with X hX
  change Gaussian.pinSteps (fun i => rest (Finset.Ico a b) i X) = residual a b X
  rw [← record_residual hab]
  exact pin_stepRecord (by simp [residual, restore, hX])

end TetrominoDeposition.Endgame.Curvature
