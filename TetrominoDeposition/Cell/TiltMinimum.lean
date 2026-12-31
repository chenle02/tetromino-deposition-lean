/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.ChordGeometryTarget
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {a s x y w p z h e d b r t X Y Z m θ L R : ℝ}

lemma objective_cont (hv : ConvexOn ℝ univ v) (s X : ℝ) :
    Continuous (objective v s X) := by
  have hc : Continuous v := continuousOn_univ.mp (hv.continuousOn isOpen_univ)
  unfold objective
  fun_prop

lemma objective_convex (hv : ConvexOn ℝ univ v) (hs : 0 < s) (X a : ℝ) :
    ConvexOn ℝ (Icc (-a) a) (objective v s X) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ l r hl hr he
  have hh := hv.2 (mem_univ x) (mem_univ y) hl hr he
  simp only [smul_eq_mul] at hh ⊢
  unfold objective
  linarith [mul_le_mul_of_nonneg_left hh hs.le]

lemma best_point (hv : ConvexOn ℝ univ v) (ha : 0 < a) (s X : ℝ) :
    ∃ x ∈ Icc (-a) a, bestValue v a s X = objective v s X x ∧
      ∀ y ∈ Icc (-a) a, objective v s X x ≤ objective v s X y :=
  isCompact_Icc.exists_sInf_image_eq_and_le (show (Icc (-a) a).Nonempty from ⟨0,neg_nonpos.mpr ha.le,ha.le⟩)
    (objective_cont hv s X).continuousOn

lemma best_le (hv : ConvexOn ℝ univ v) (ha : 0 < a) (s X : ℝ) (hx : x ∈ Icc (-a) a) :
    bestValue v a s X ≤ objective v s X x := by
  obtain ⟨_,_,he,hh⟩ := best_point hv ha s X
  exact he.trans_le (hh x hx)

lemma loss_nonneg (hv : ConvexOn ℝ univ v) (ha : 0 < a) (s X : ℝ) (hx : x ∈ Icc (-a) a) :
    0 ≤ tiltLoss v a s X x := sub_nonneg.mpr (best_le hv ha s X hx)

lemma loss_iff (hv : ConvexOn ℝ univ v) (ha : 0 < a) :
    X ∈ allowed v a s w e ↔ tiltLoss v a s X w ≤ e := by
  unfold tiltLoss
  constructor
  · obtain ⟨x,hx,he,_⟩ := best_point hv ha s X
    rw [he]
    unfold objective
    intro h
    linarith [h x hx]
  intro h x hx
  have he := best_le hv ha s X hx
  unfold objective at he h
  linarith

end Chord

end TetrominoDeposition.Cell
