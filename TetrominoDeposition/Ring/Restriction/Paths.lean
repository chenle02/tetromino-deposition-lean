/-
Le Chen. Pathwise facts about the search restricted to a window. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Restriction.Target
public import TetrominoDeposition.Ring.ConditionalReturn.Rewards
public import TetrominoDeposition.Ring.Walk

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Restriction

open Graphical Lift Confined Returns

variable {L : ℕ}

lemma weights_finite (w : List (Letter L)) (x : ℤ) (r : ℝ) : (weights w x r).Finite := by
  apply ((paths_finite w x).image fun p => p.2.2).subset
  rintro q ⟨y,_,⟨zs,hw,_⟩,_⟩
  exact ⟨(zs,y,q),hw,rfl⟩

lemma weights_stay (w : List (Letter L)) (x : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ q ∈ weights w x r, 0 ≤ q := by
  obtain ⟨q,hq,hp⟩ := word_stays w x
  refine ⟨q,⟨x,{x},hp,fun z hz => ?_⟩,hq⟩
  rw [mem_singleton_iff] at hz
  rwa [hz,sub_self,abs_zero]

lemma weights_greatest (w : List (Letter L)) (x : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    IsGreatest (weights w x r) (sSup (weights w x r)) := by
  obtain ⟨q,hq,_⟩ := weights_stay w x hr
  have hn : (weights w x r).Nonempty := ⟨q,hq⟩
  exact hn.isGreatest_csSup (weights_finite w x r)

private lemma flat_top (hw : Fits w) (x : ℤ) :
    IsGreatest ((fun p : List ℤ × ℤ × ℤ => (p.2.2 : ℝ)) '' Paths w x)
      (run w 0 (x : ZMod L)) := by
  simpa only [Pi.zero_apply,zero_add] using paths_top hw 0 x

/-- The restricted maximum never exceeds the flat height. -/
lemma weights_le_run {w : List (Letter L)} (hw : Fits w) (x : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    ((sSup (weights w x r) : ℤ) : ℝ) ≤ run w 0 (x : ZMod L) := by
  obtain ⟨y,_,⟨zs,hp,_⟩,_⟩ := (weights_greatest w x hr).1
  exact (flat_top hw x).2 ⟨(zs,y,sSup (weights w x r)),hp,rfl⟩

/-- A return confined to radius r' ≤ r is a path confined to radius r. -/
lemma confined_le_weights (w : List (Letter L)) (x : ℤ) {r' r : ℝ} (hr' : 0 ≤ r')
    (hrr : r' ≤ r) :
    sSup (confinedWeights w x r') ≤ sSup (weights w x r) := by
  obtain ⟨V,ht,hV⟩ := (confined_greatest w x hr').1
  exact (weights_greatest w x (hr'.trans hrr)).2
    ⟨x,V,ht,fun z hz => (hV z hz).trans hrr⟩

/-- A strict gain over the restricted maximum, above a level m, is made by a
path that leaves the window: some visited lift lies at distance more than r. -/
lemma gain_leaves {w : List (Letter L)} (hw : Fits w) (x : ℤ) {r : ℝ} (hr : 0 ≤ r) (m : ℝ)
    (hgain : ((sSup (weights w x r) : ℤ) : ℝ) < run w 0 (x : ZMod L))
    (hm : m < run w 0 (x : ZMod L)) :
    ∃ p ∈ Paths w x, (∃ z ∈ x :: p.1, r < |(z:ℝ) - x|) ∧ m < (p.2.2 : ℝ) := by
  let m' := max m ((sSup (weights w x r) : ℤ) : ℝ)
  have hm' : m' < run w 0 (x : ZMod L) := max_lt hm hgain
  obtain ⟨z,p,hp,⟨hz,_⟩,hq⟩ := (wins_height hw x m').mpr hm'
  rw [List.mem_singleton] at hz
  subst hz
  have hq' : m' < (p.2.2 : ℝ) := by simpa using hq
  refine ⟨p,hp,?_,(le_max_left _ _).trans_lt hq'⟩
  by_contra hno
  push Not at hno
  have hin : p.2.2 ∈ weights w z r := ⟨p.2.1,seen z p.1,⟨p.1,hp,rfl⟩,fun y hy => hno y hy⟩
  have hle : (p.2.2 : ℝ) ≤ ((sSup (weights w z r) : ℤ) : ℝ) :=
    Int.cast_le.mpr ((weights_greatest w z hr).2 hin)
  exact absurd (hle.trans (le_max_right m _)) (not_le.mpr hq')

end TetrominoDeposition.Ring.Restriction
