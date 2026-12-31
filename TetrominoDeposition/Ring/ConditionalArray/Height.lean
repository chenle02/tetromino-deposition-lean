/-
Le Chen. Comparing passage extrema to arbitrary incoming heights. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.Scores
public import TetrominoDeposition.Ring.Extremes
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.Passages

variable {L : ℕ} [NeZero L] {w : List (Letter L)} {h E : ℝ} {x y : ZMod L} {k : ℤ}

/-- With a free input, maximizing over pairs agrees with the flat maximum. -/
lemma excess_eq (hw : Fits w) (h : ℝ) :
    excess w h = max (peak (run w 0) - h) 0 := by
  apply le_antisymm
  · refine excess_le (le_max_right _ _) ?_
    intro x y k hk
    have hl : (k:ℝ) ≤ run w 0 x := (flat_incoming hw x).2 ⟨y,k,hk,rfl⟩
    refine le_trans ?_ (le_max_left _ _)
    linarith only [hl,le_peak (run w 0) x]
  · obtain ⟨x,hx⟩ := peak_attained (run w 0)
    obtain ⟨y,k,hk,hq⟩ := (flat_incoming hw x).1
    rw [hx,hq]
    exact excess_at hk h

lemma excess_le_of_pairs (ha : allPairs w h E) : excess w h ≤ E := by
  obtain ⟨_,_,hb⟩ := ha 0 0
  refine excess_le ((abs_nonneg _).trans hb) ?_
  intro x y k hk
  obtain ⟨r,hr,he⟩ := ha x y
  have heq : k = r := WithBot.coe_inj.mp (hk.symm.trans hr)
  rw [heq]
  exact (abs_le.mp he).2

/-- A path from output x to input y contributes the height at y plus its reward. -/
lemma weight_run (hw : Fits w) (f : Surface L) (hk : k ∈ weightsAt w y x) :
    f y + (k:ℝ) ≤ run w f x := by
  obtain ⟨zs,z,hp,hz⟩ := hk
  have hb : f (z : ZMod L) + (k:ℝ) ≤ run w f ((x.val : ℤ) : ZMod L) :=
    (paths_top hw f x.val).2 ⟨(zs,z,k),hp,rfl⟩
  rwa [hz,Int.cast_natCast,ZMod.natCast_zmod_val] at hb

lemma peak_step (hw : Fits w) (f : Surface L) (h : ℝ) :
    peak (run w f) ≤ peak f + h + excess w h := by
  rw [excess_eq hw]
  linarith only [peak_upper hw f,le_max_left (peak (run w 0) - h) 0]

lemma low_step (hw : Fits w) (f : Surface L) (h : ℝ) :
    low f + h - deficit w h ≤ low (run w f) := by
  refine Finset.le_inf' _ _ fun x _ => ?_
  change low f + h - deficit w h ≤ run w f x
  obtain ⟨k,hk,hm⟩ := diagonal w x
  have hd : h - (k:ℝ) ≤ deficit w h := (le_max_left _ _).trans (deficit_at hk h)
  linarith only [hd,low_le f x,weight_run hw f hm]

lemma low_pairs (hw : Fits w) (f : Surface L) (ha : allPairs w h E) :
    peak f + h - E ≤ low (run w f) := by
  obtain ⟨y,hy⟩ := peak_attained f
  refine Finset.le_inf' _ _ fun x _ => ?_
  change peak f + h - E ≤ run w f x
  obtain ⟨k,hk,he⟩ := ha x y
  have hl := weight_run hw f ((passage_coe_iff w y x k).mp hk).1
  linarith only [hy,hl,(abs_le.mp he).1]

end TetrominoDeposition.Ring.Passages
