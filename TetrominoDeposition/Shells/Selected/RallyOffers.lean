/-
Le Chen. Scoring a history with a finite list of real offers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Meetings
public import TetrominoDeposition.Shells.Selected.Heights
public import TetrominoDeposition.Shells.Diameter.Prices
public import TetrominoDeposition.Shells.Diameter.SpliceJoin
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Rally

variable {X : AxisZ} {T : ℝ} {m : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ}
  {p q : History} {s b : ℝ} {right : Bool}

def Choices (T : ℝ) (X : AxisZ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (site : Fin m → ℤ) (r : Fin m → ℝ) (right : Bool),
    ∃ p, Chosen T site r right X p

lemma scored : Scores (slab 0 T X) (Free site r) p s ↔
    slab 0 T X p ∧ ∃ i : Fin m, site i = p.start ∧ s = r i + p.reward :=
  scores_iff (l := Layout.free site)

lemma chosen_winner (hp : Chosen T site r right X p) :
    Winner (slab 0 T X) (Free site r) p := hp.1

lemma chosen_slab (hp : Chosen T site r right X p) : slab 0 T X p := by
  obtain ⟨_,_,_,h,_⟩ := chosen_winner hp
  exact h.1

lemma chosen_contender (hp : Chosen T site r right X p) (hb : 0 ≤ b) :
    Contender (slab 0 T X) (Free site r) b p := ⟨0,chosen_winner hp,hb⟩

lemma chosen_max (hp : Chosen T site r right X p)
    (hq : slab 0 T X q) (he : q.start = p.start) : q.reward ≤ p.reward := by
  obtain ⟨a,u,hm,hs,hu⟩ := chosen_winner hp
  obtain ⟨_,i,hi,rfl⟩ := scored.mp hs
  have hq' := (maximum_iff.mp hm).2 q (r i + q.reward)
    (scored.mpr ⟨hq,i,hi.trans he.symm,rfl⟩)
  exact Int.cast_le (R := ℝ) |>.mp (by linarith)

lemma contender_own (hp : Contender (slab 0 T X) (Free site r) b p)
    (hq : slab 0 T X q) (he : q.start = p.start) : (q.reward:ℝ) - p.reward ≤ b := by
  obtain ⟨_,⟨a,u,hm,hs,rfl⟩,hu⟩ := hp
  obtain ⟨_,i,hi,rfl⟩ := scored.mp hs
  have hq' := (maximum_iff.mp hm).2 q (r i + q.reward)
    (scored.mpr ⟨hq,i,hi.trans he.symm,rfl⟩)
  linarith

lemma contender_start (hp : Contender (slab 0 T X) (Free site r) b p) :
    ∃ i, site i = p.start := by
  obtain ⟨_,⟨_,_,_,hs,_⟩,_⟩ := hp
  obtain ⟨_,i,hi,_⟩ := scored.mp hs
  exact ⟨i,hi⟩

end Rally

end TetrominoDeposition.Shells.Selected
