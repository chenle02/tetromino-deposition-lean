/-
Le Chen. P:sh-chord A4a. Energy for marked anchor records. Book, Chapters 14 and 20. Adapted
from Cell/SoloTail, SplitFine, ChildInduction, GroupPieces, FreshPair.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Counting.Splitting

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (ramp_pull time_step)

namespace MarkReplace.Counting

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {μ : Measure Mark}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y z p c A C S Y π : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}

variable (hc : Inputs μ ρ frames labels)

section SoloTail

lemma oneEffect_shift (t l h d : Time) (X : FilmL ρ) :
    oneEffect hc t (l+h) l d X =
      oneEffect hc (t+l) h l d (projectPiece hc t l X) := by
  have he : t+l ≤ t+l+h+l := le_trans le_self_add le_self_add
  unfold oneEffect keepOne
  rw [← add_assoc t l h,add_assoc l h l,add_assoc l (h+l) d,
    ← proj_comm hc he d X,proj_adjacent_rev,proj_adjacent_rev]

def fineLoss (hc : Inputs μ ρ frames labels) (t l : Time) (n : ℕ) (X : FilmL ρ) :=
  ∑ k ∈ Finset.range n, pieceLoss hc (t+(k:Time)*l) l X

def soloLoss (hc : Inputs μ ρ frames labels) (t l : Time) (n : ℕ) (X : FilmL ρ) :=
  ∑ k ∈ Finset.range n, ‖oneEffect hc t ((k:Time)*l) l (((n-(k+1):ℕ):Time)*l) X‖^2

end SoloTail

section SplitFine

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

end SplitFine

section ChildInduction

lemma count_fine (t l : Time) (n : ℕ) (X : FilmL ρ) :
    pieceLoss hc t ((n:Time)*l) X ≤ fineLoss hc t l n X := by
  induction n generalizing t X with
  | zero => simp [loss_empty,fineLoss]
  | succ n ih =>
    rw [time_step,loss_split,fine_next,add_comm (pieceLoss _ _ _ _)]
    exact add_le_add_left ((ih (t+l) _).trans (fine_below hc t l n X)) _

lemma count_solo (t l : Time) (n : ℕ) (X : FilmL ρ) :
    2*pieceLoss hc t ((n:Time)*l) X ≤ fineLoss hc t l n X+soloLoss hc t l n X := by
  induction n generalizing t X with
  | zero => simp [loss_empty,fineLoss,soloLoss]
  | succ n ih =>
    rw [time_step,loss_split,fine_next,solo_next]
    have ht := ih (t+l) (projectPiece hc t l X)
    have hf := count_fine hc (t+l) l n (X-projectPiece hc t l X)
    linarith only [ht,hf,fine_orthogonal hc t l n X,front_loss hc t l ((n:Time)*l) X]

end ChildInduction

section GroupPieces

lemma fine_group (l : Time) (n j : ℕ) (X : FilmL ρ) :
    (∑ i ∈ Finset.range j, fineLoss hc ((i:Time)*((n:Time)*l)) l n X) =
      fineLoss hc 0 l (j*n) X := by
  induction j with
  | zero => simp [fineLoss]
  | succ j ih =>
    rw [Finset.sum_range_succ,ih,Nat.succ_mul]
    unfold fineLoss
    rw [Finset.sum_range_add]
    simp only [zero_add,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc]

lemma count_group (hl : (n:Time)*l = s) (j : ℕ) (X : FilmL ρ) :
    2*fineLoss hc 0 s j X ≤ fineLoss hc 0 l (j*n) X+
      ∑ i ∈ Finset.range j, soloLoss hc ((i:Time)*s) l n X := by
  subst s
  rw [← fine_group hc l n j X]
  conv_lhs => rw [fineLoss,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [zero_add]
  exact count_solo hc _ _ _ _

end GroupPieces

section FreshPair

include hc in
lemma alternate_square (t s : Time) (X : FilmL ρ) :
    (∫ p : Film × Film, X (alternate t s p)^2 ∂ρ.prod ρ) = ‖X‖^2 := by
  rw [film_square]
  exact (ramp_pull (refresh_mp hc t s) (Lp.memLp X).integrable_sq.aemeasurable).integral_eq

lemma double_loss (t s : Time) (X : FilmL ρ) :
    (∫ p : Film × Film, (X p.1-X (alternate t s p))^2 ∂ρ.prod ρ) =
      2*pieceLoss hc t s X := by
  have hf : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have hi : Integrable (fun p : Film × Film => (X p.1)^2) (ρ.prod ρ) :=
    ((Lp.memLp X).comp_measurePreserving hf).integrable_sq
  have hj := alternate_pair hc t s X X
  have hk : Integrable (fun p : Film × Film => (X (alternate t s p))^2) (ρ.prod ρ) :=
    (alternate_mem hc t s (Lp.memLp X)).integrable_sq
  have he : (∫ p : Film × Film, (X p.1)^2 ∂ρ.prod ρ) = ‖X‖^2 :=
    (ramp_pull hf (Lp.memLp X).integrable_sq.aemeasurable).integral_eq.trans
      (film_square X).symm
  have hn : Integrable (fun p : Film × Film => (X p.1)^2-2*(X p.1*X (alternate t s p)))
      (ρ.prod ρ) := hi.sub (hj.const_mul 2)
  simp_rw [sub_sq, mul_assoc (2:ℝ)]
  rw [integral_add hn hk,integral_sub hi (hj.const_mul 2),integral_const_mul,
    he,alternate_square hc,← proj_pair hc,proj_self]
  linarith only [proj_pythagoras hc t s X]

end FreshPair

end MarkReplace.Counting

end TetrominoDeposition.Sh.Link
