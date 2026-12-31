/-
Le Chen. P:sh-chord A4a. Splitting for marked anchor records. Book, Chapters 14 and 20.
Adapted from Cell/ProjectionEnergy, ParentLoss, SoloProjection, SoloLoss.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Counting.Commutation

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell

namespace MarkReplace.Counting

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {μ : Measure Mark}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y z p c A C S Y π : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}

variable (hc : Inputs μ ρ frames labels)

section ProjectionEnergy

def pieceLoss (hc : Inputs μ ρ frames labels) (t s : Time) (X : FilmL ρ) :=
  ‖X-projectPiece hc t s X‖^2

lemma proj_perp (t s : Time) (X Y : FilmL ρ) :
    inner ℝ (X-projectPiece hc t s X) (projectPiece hc t s Y) = 0 := by
  rw [inner_sub_left,proj_symmetric,proj_idem,sub_self]

lemma proj_pythagoras (t s : Time) (X : FilmL ρ) :
    pieceLoss hc t s X + ‖projectPiece hc t s X‖^2 = ‖X‖^2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (proj_perp hc t s X X)
  rw [sub_add_cancel] at h
  simpa only [pieceLoss,sq] using h.symm

lemma proj_contract (t s : Time) (X : FilmL ρ) :
    ‖projectPiece hc t s X‖^2 ≤ ‖X‖^2 := by
  rw [← proj_pythagoras hc t s X]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma proj_self (t s : Time) (X : FilmL ρ) :
    inner ℝ X (projectPiece hc t s X) = ‖projectPiece hc t s X‖^2 := by
  rw [← real_inner_self_eq_norm_sq,proj_symmetric,proj_idem]

lemma loss_empty (t : Time) (X : FilmL ρ) : pieceLoss hc t 0 X = 0 := by
  simp [pieceLoss,proj_origin]

end ProjectionEnergy

section ParentLoss

lemma proj_adjacent_rev (t s d : Time) (X : FilmL ρ) :
    projectPiece hc (t+s) d (projectPiece hc t s X) = projectPiece hc t (s+d) X := by
  rw [← proj_comm hc (le_refl (t+s)),proj_adjacent]

lemma loss_split (t s d : Time) (X : FilmL ρ) :
    pieceLoss hc t (s+d) X =
      pieceLoss hc t s X + pieceLoss hc (t+s) d (projectPiece hc t s X) := by
  have hx := proj_pythagoras hc (t+s) d (projectPiece hc t s X)
  rw [proj_adjacent_rev] at hx
  linarith only [hx,proj_pythagoras hc t s X,proj_pythagoras hc t (s+d) X]

lemma loss_orthogonal (ht : t+s ≤ u) (d : Time) (X : FilmL ρ) :
    pieceLoss hc u d X =
      pieceLoss hc u d (X-projectPiece hc t s X) +
      pieceLoss hc u d (projectPiece hc t s X) := by
  have h := proj_pythagoras hc t s (projectPiece hc u d X)
  unfold pieceLoss at h
  rw [proj_comm hc ht] at h
  have h₁ := proj_pythagoras hc u d (X-projectPiece hc t s X)
  rw [proj_sub] at h₁
  have h₂ := proj_pythagoras hc t s X
  unfold pieceLoss at h₂
  linarith only [h,h₁,h₂,proj_pythagoras hc u d X,
    proj_pythagoras hc u d (projectPiece hc t s X)]

lemma loss_monotone (ht : t+s ≤ u) (d : Time) (X : FilmL ρ) :
    pieceLoss hc u d (projectPiece hc t s X) ≤ pieceLoss hc u d X := by
  rw [loss_orthogonal hc ht d X]
  exact le_add_of_nonneg_left (sq_nonneg _)

end ParentLoss

section SoloProjection

def keepOne (hc : Inputs μ ρ frames labels) (t h l d : Time) (X : FilmL ρ) :=
  projectPiece hc t h (projectPiece hc (t+h+l) d X)

def oneEffect (hc : Inputs μ ρ frames labels) (t h l d : Time) (X : FilmL ρ) :=
  keepOne hc t h l d X - projectPiece hc t (h+l+d) X

lemma keep_symm (t h l d : Time) (X Y : FilmL ρ) :
    inner ℝ (keepOne hc t h l d X) Y = inner ℝ X (keepOne hc t h l d Y) := by
  unfold keepOne
  rw [proj_symmetric,proj_symmetric,proj_comm hc (le_self_add : t+h ≤ t+h+l)]

lemma keep_twice (t h l d : Time) (X : FilmL ρ) :
    keepOne hc t h l d (keepOne hc t h l d X) = keepOne hc t h l d X := by
  unfold keepOne
  rw [← proj_comm hc (le_self_add : t+h ≤ t+h+l) d (projectPiece hc (t+h+l) d X),
    proj_idem,proj_idem]

lemma keep_parent (t h l d : Time) (X : FilmL ρ) :
    keepOne hc t h l d (projectPiece hc t (h+l+d) X) = projectPiece hc t (h+l+d) X := by
  have h₁ : projectPiece hc (t+h+l) d (projectPiece hc t (h+l+d) X) =
      projectPiece hc t (h+l+d) X := by
    rw [add_assoc t h l,← proj_adjacent_rev hc t (h+l) d,proj_idem]
  unfold keepOne
  rw [h₁,add_assoc h l d,← proj_adjacent hc t h (l+d),proj_idem]

end SoloProjection

section SoloLoss

lemma oneEffect_pair (t h l d : Time) (X : FilmL ρ) :
    ‖oneEffect hc t h l d X‖^2 = inner ℝ X (oneEffect hc t h l d X) := by
  let Y := projectPiece hc t (h+l+d) X
  let U := keepOne hc t h l d X
  have h₁ : inner ℝ U U = inner ℝ X U := by
    unfold U
    rw [keep_symm,keep_twice]
  have h₂ : inner ℝ U Y = inner ℝ X Y := by
    unfold U Y
    rw [keep_symm,keep_parent]
  have h₃ : inner ℝ Y Y = inner ℝ X Y := by
    unfold Y
    rw [proj_symmetric,proj_idem]
  change ‖U-Y‖^2 = inner ℝ X (U-Y)
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    inner_sub_right,real_inner_comm U Y,h₁,h₂,h₃]
  ring

lemma oneEffect_front (t l d : Time) (X : FilmL ρ) :
    oneEffect hc t 0 l d X = projectPiece hc (t+l) d (X-projectPiece hc t l X) := by
  rw [oneEffect,keepOne,zero_add,add_zero,proj_origin,proj_sub,proj_adjacent_rev]

lemma front_loss (t l d : Time) (X : FilmL ρ) :
    pieceLoss hc (t+l) d (X-projectPiece hc t l X)+‖oneEffect hc t 0 l d X‖^2 =
      pieceLoss hc t l X := by
  rw [oneEffect_front]
  exact proj_pythagoras hc (t+l) d _

end SoloLoss

end MarkReplace.Counting

end TetrominoDeposition.Sh.Link
