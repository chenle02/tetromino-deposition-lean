/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.SoloTail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y z p c A C S Y π : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}

variable (hc : MarkedClocks α ρ frames flags)

lemma fine_next (t l : Time) (n : ℕ) (X : FilmL ρ) :
    fineLoss hc t l (n+1) X = fineLoss hc (t+l) l n X + pieceLoss hc t l X := by
  unfold fineLoss
  rw [Finset.sum_range_succ']
  simp only [time_step,Nat.cast_zero,zero_mul,add_zero,add_assoc]

lemma solo_next (t l : Time) (n : ℕ) (X : FilmL ρ) :
    soloLoss hc t l (n+1) X =
      soloLoss hc (t+l) l n (projectPiece hc t l X) +
        ‖oneEffect hc t 0 l ((n:Time)*l) X‖^2 := by
  unfold soloLoss
  rw [Finset.sum_range_succ']
  simp only [time_step,Nat.cast_zero,zero_mul,Nat.add_sub_add_right,Nat.zero_add,
    Nat.add_sub_cancel,oneEffect_shift]

lemma fine_orthogonal (t l : Time) (n : ℕ) (X : FilmL ρ) :
    fineLoss hc (t+l) l n X =
      fineLoss hc (t+l) l n (X-projectPiece hc t l X) +
      fineLoss hc (t+l) l n (projectPiece hc t l X) := by
  unfold fineLoss
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => loss_orthogonal hc le_self_add l X

lemma fine_below (t l : Time) (n : ℕ) (X : FilmL ρ) :
    fineLoss hc (t+l) l n (projectPiece hc t l X) ≤ fineLoss hc (t+l) l n X :=
  Finset.sum_le_sum fun _ _ => loss_monotone hc le_self_add l X

end Chord

end TetrominoDeposition.Cell
