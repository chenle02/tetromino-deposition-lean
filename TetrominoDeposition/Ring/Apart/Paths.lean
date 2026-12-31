/-
Le Chen. Upper and lower tests for the two flat heights. Book L:rc-apart, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalExit.Band
public import TetrominoDeposition.Ring.ConditionalReturn.Rewards
public import TetrominoDeposition.Ring.Extremes

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Separation

open Graphical Lift Confined Returns

variable {L : ℕ} [NeZero L] {w : List (Letter L)}

omit [NeZero L] in
/-- At a winning lift, either the best flat path stays in the local
interval or it is itself an escape with the required score. -/
lemma flat_upper (hw : Fits w) (z : ℤ) {b e d H : ℝ} (he : H ≤ e)
    (hl : ∀ (y q : ℤ) (V : Set ℤ), V ⊆ {i : ℤ | |(i:ℝ)-z| ≤ d} →
      traceRing w z y q V → (q:ℝ) ≤ e)
    (hn : ¬ wins (some (exitStarts z (b^2),z,d)) 0 0 H w) :
    run w 0 (z : ZMod L) ≤ e := by
  have ht : IsGreatest ((fun p : List ℤ × ℤ × ℤ => (p.2.2 : ℝ)) '' Paths w z)
      (run w 0 (z : ZMod L)) := by
    simpa only [Pi.zero_apply,zero_add] using paths_top hw 0 z
  obtain ⟨⟨zs,y,q⟩,hp,hq⟩ := ht.1
  change (q:ℝ) = _ at hq
  rw [← hq]
  by_contra! h
  apply hn
  refine ⟨z,(zs,y,q),hp,⟨(Escape.exitStarts_iff _ _ _).mpr ?_,?_⟩,?_⟩
  · simpa using sq_nonneg b
  · by_contra hh
    apply h.not_ge
    refine hl y q (seen z zs) ?_ ⟨zs,hp,rfl⟩
    exact fun i hi => le_of_not_gt fun hv => hh ⟨i,hi,hv.le⟩
  · simpa using he.trans_lt h

/-- Adding the input can reduce the separation by at most its range. -/
lemma gap (hw : Fits w) {x y : ZMod L} (p : Surface L) {a u : ℝ}
    (hx : run w 0 x ≤ u - 3*a) (hy : u - a ≤ run w 0 y)
    (hr : peak p - low p ≤ a) :
    a ≤ |run w p x - run w p y| := by
  have h₁ : run w p x ≤ run w 0 x + peak p :=
    run_compare hw p 0 (peak p) (fun i => by simpa using le_peak p i) x
  have h₂ : run w 0 y ≤ run w p y + -low p := by
    refine run_compare hw 0 p (-low p) (fun i => ?_) y
    simpa only [Pi.zero_apply,← sub_eq_add_neg,sub_nonneg] using low_le p i
  exact (show a ≤ -(run w p x - run w p y) by
    linarith only [hr,hx,hy,h₁,h₂]).trans (neg_le_abs _)

end TetrominoDeposition.Ring.Separation
