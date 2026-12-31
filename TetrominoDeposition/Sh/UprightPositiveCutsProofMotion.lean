/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Read the IV.2 range and both offset bounds on each
of the six options. The input face gives a visit, with half the tolerance reserved for motion.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofReady

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First

open Graphical (Time Counts Clocks good)
open Shells Cuts
open Shells.Variables (Scales radius)
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre post)
universe u v
variable {S : Scales} {d : Data} {m : Counts} {o : Cut} {X : Cell.AxisZ}
  {v r W Z w h δ C L : ℝ}

lemma movement {a : Layer} {p : History} {opt : ZeroOption}
    (hc : Swaps.Controlled p opt v (8*r) (Z*W) C (δ*r) (w/2*W))
    (hr : 0 < r) (hb : p.On opt (before 0)) (ha : p.On opt a) (ht : |time a| ≤ 8*r)
    (hδ : h ≤ δ) (he : |time a| = h*r) :
    |(p.site a : ℝ) - p.site (before 0)| ≤ w/2*W := by
  have hz : Variables.nearTime (8*r) (before 0) := by
    change |(0:ℝ)| ≤ _
    rw [abs_zero]
    positivity
  have hm := mul_le_mul_of_nonneg_right hδ hr.le
  rcases le_total a (before 0) with hl | hl
  · rw [abs_sub_comm]
    apply (hc.2 a _ ha hb hl ht hz).2
    change 0 - time a ≤ _
    linarith [neg_le_abs (time a)]
  · apply (hc.2 _ a hb ha hl hz ht).2
    change time a - 0 ≤ _
    linarith [le_abs_self (time a)]

lemma window_of_motion (paths : UprightPaths.{u}) (hs : Windows.Admissible (system d m o))
    (hx : Reads (system d m o) X) (hd : Ready S d o L r) (hδ : h ≤ δ)
    (hc : ∀ opt, Swaps.LongPaths X opt v r (S.W r) (S.B r) 8 1 Z δ (w/2)
      (d.n^(6:ℝ))) :
    Window S L r Z w h (system d m o) := by
  intro opt _ J p c hp hb ht
  obtain ⟨_,h1,h2⟩ := hp.1
  have he : p.duration = d.H := by
    rw [History.duration,h1,h2]
    change ((d.H : ℝ) - o.1) - -o.1 = _
    ring
  have hl : time p.first ≤ 0 := by
    rw [h1]
    exact neg_nonpos.mpr hs.time.1.le
  have hu : 0 ≤ time p.last := by
    rw [h2]
    exact (Windows.clock_times hs).1.le
  have hz := (cut_faces hs hp).1
  have hnear := ht _ hz rfl
  have hv : Variables.Visit p opt (8*r) (1*S.W r) := by
    refine ⟨_,hz,?_,hnear.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hd.width)⟩
    change |(0:ℝ)| ≤ _
    rw [abs_zero]
    exact mul_nonneg (by norm_num) hd.pos.le
  have hco := competes paths hs hx hp ((sub_le_sub_left hd.cap_le _).trans hb)
  have hctl := hc opt _ _ _ (hd.starts J) p (hd.long.trans_eq he.symm)
    (he.trans_le hd.duration) hl hu hco hv
  intro a ha htime
  refine ⟨hctl.1 a ha htime,?_⟩
  intro hoff
  have hm := movement hctl hd.pos hz ha htime hδ hoff
  have hsmall := hnear.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hd.width)
  rw [abs_le] at hsmall hm ⊢
  constructor <;> linarith

end TetrominoDeposition.Sh.Upright.Refill.First
