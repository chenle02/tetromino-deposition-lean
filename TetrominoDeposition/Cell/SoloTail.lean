/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.SoloLoss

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

lemma oneEffect_shift (t l h d : Time) (X : FilmL ρ) :
    oneEffect hc t (l+h) l d X =
      oneEffect hc (t+l) h l d (projectPiece hc t l X) := by
  have he : t+l ≤ t+l+h+l := le_trans le_self_add le_self_add
  unfold oneEffect keepOne
  rw [← add_assoc t l h,add_assoc l h l,add_assoc l (h+l) d,
    ← proj_comm hc he d X,proj_adjacent_rev,proj_adjacent_rev]

def fineLoss (hc : MarkedClocks α ρ frames flags) (t l : Time) (n : ℕ) (X : FilmL ρ) :=
  ∑ k ∈ Finset.range n, pieceLoss hc (t+(k:Time)*l) l X

def soloLoss (hc : MarkedClocks α ρ frames flags) (t l : Time) (n : ℕ) (X : FilmL ρ) :=
  ∑ k ∈ Finset.range n, ‖oneEffect hc t ((k:Time)*l) l (((n-(k+1):ℕ):Time)*l) X‖^2

lemma time_step (k : ℕ) (l : Time) : ((k+1:ℕ):Time)*l = l+(k:Time)*l := by
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]

end Chord

end TetrominoDeposition.Cell
