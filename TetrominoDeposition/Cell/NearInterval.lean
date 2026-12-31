/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.TiltMinimum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {a s x y w p z h e d b r t X Y Z m θ L R : ℝ}

lemma near_convex (hv : ConvexOn ℝ univ v) (hs : 0 < s) (X a h : ℝ) :
    Convex ℝ (nearSlopes v a s X h) :=
  (objective_convex hv hs X a).convex_le _

lemma near_extrema (hv : ConvexOn ℝ univ v) (ha : 0 < a) (hh : 0 < h) (s X : ℝ) :
    let J := nearSlopes v a s X h
    IsLeast J (sInf J) ∧ IsGreatest J (sSup J) := by
  intro J
  obtain ⟨p,hp,he,_⟩ := best_point hv ha s X
  have hn : J.Nonempty := ⟨p,hp,by linarith⟩
  have hc : IsClosed J :=
    isClosed_Icc.isClosed_le (objective_cont hv s X).continuousOn continuousOn_const
  have hk : IsCompact J := isCompact_Icc.of_isClosed_subset hc fun _ hx => hx.1
  exact ⟨hk.isLeast_sInf hn,hk.isGreatest_sSup hn⟩

lemma near_interval (hv : ConvexOn ℝ univ v) (ha : 0 < a) (hs : 0 < s)
    (hh : 0 < h) (X : ℝ) :
    let J := nearSlopes v a s X h
    J = Icc (sInf J) (sSup J) := by
  intro J
  obtain ⟨hl,hr⟩ := near_extrema hv ha hh s X
  exact Set.Subset.antisymm (fun _ hx => ⟨hl.2 hx,hr.2 hx⟩)
    ((near_convex hv hs X a h).ordConnected.out hl.1 hr.1)

lemma near_distance (hv : ConvexOn ℝ univ v) (ha : 0 < a) (hh : 0 < h)
    (hx : x ∈ nearSlopes v a s X h) (hy : y ∈ nearSlopes v a s X h) :
    let J := nearSlopes v a s X h
    |x-y| ≤ sSup J - sInf J := by
  obtain ⟨hl,hr⟩ := near_extrema hv ha hh s X
  exact abs_le.mpr ⟨by linarith [hl.2 hx,hr.2 hy],sub_le_sub (hr.2 hx) (hl.2 hy)⟩

end Chord

end TetrominoDeposition.Cell
