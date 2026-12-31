/-
Le Chen. Keep the greatest offer in each occupied rounding interval. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.GridSites
public import TetrominoDeposition.Gaussian.SmoothMean
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {I : Finset ℤ} {d : ℕ}

def gridOffer (I : Finset ℤ) (d : ℕ) (f : ℤ → ℝ) (j : ℤ) : ℝ :=
  if h : (I.filter fun i => gridRound d i = j).Nonempty then
    (I.filter fun i => gridRound d i = j).sup' h f
  else 0

lemma gridOffer_le (f : ℤ → ℝ) {i : ℤ} (hi : i ∈ I) :
    f i ≤ gridOffer I d f (gridRound d i) := by
  have hj : i ∈ I.filter (fun k => gridRound d k = gridRound d i) :=
    Finset.mem_filter.mpr ⟨hi,rfl⟩
  rw [gridOffer, dite_eq_left (show (I.filter _).Nonempty from ⟨i,hj⟩)]
  exact Finset.le_sup' f hj

lemma gridOffer_attained (f : ℤ → ℝ) {j : ℤ} (hj : j ∈ I.image (gridRound d)) :
    ∃ i ∈ I, gridRound d i = j ∧ gridOffer I d f j = f i := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
  have hn : (I.filter fun i => gridRound d i = gridRound d k).Nonempty :=
    ⟨k,Finset.mem_filter.mpr ⟨hk,rfl⟩⟩
  rw [gridOffer, dite_eq_left hn]
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hn f
  exact ⟨i,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2,he⟩

/-- Compare the two winners, allowing ties in either maximum. -/
lemma grid_error (d : ℕ) (hI : I.Nonempty) (f : ℤ → ℝ) (X : Profile ℝ) :
    ∃ i ∈ I, |offered I hI f X -
        offered (I.image (gridRound d)) (hI.image _) (gridOffer I d f) X| ≤
      |X i - X (gridRound d i)| := by
  unfold offered
  rcases le_total (I.sup' hI fun i => X i + f i)
    ((I.image (gridRound d)).sup' (hI.image _) fun j => X j + gridOffer I d f j) with h|h
  · obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup' (hI.image (gridRound d))
      (fun j => X j + gridOffer I d f j)
    obtain ⟨i,hi,rfl,hg⟩ := gridOffer_attained f hj
    refine ⟨i,hi,?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr h),he,hg]
    exact le_trans (by linarith only [Finset.le_sup' (fun k => X k + f k) hi])
      (neg_le_abs (X i - X (gridRound d i)))
  · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hI (fun k => X k + f k)
    refine ⟨i,hi,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h),he]
    have hj := Finset.le_sup' (fun j => X j + gridOffer I d f j)
      (Finset.mem_image_of_mem (gridRound d) hi)
    exact le_trans (by linarith only [hj,gridOffer_le (d := d) f hi])
      (le_abs_self (X i - X (gridRound d i)))

end TetrominoDeposition.Gaussian
