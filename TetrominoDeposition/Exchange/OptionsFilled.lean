/-
Le Chen. After new clocks in the box the new system has the evidence of the
count of meetings at the same centre. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsFilledMax
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Count

/-- The outer pieces of both old witnesses, of loss at most D, apart up to the entrance. -/
structure OldWitness (v N r W K C D : ℝ) (u : ℝ) (y : ℤ) (X : AxisZ) (f : Rewards)
    (L R : Bool → History) (i k : Bool → ℤ) (s t : Bool → ℝ) : Prop where
  pieces : ∀ j, Pieces v N r W C (u,(y:ℝ)) X f j (L j) (R j) (i j) (k j) (s j) (t j)
  enter : ∀ j, |(i j:ℝ)-y| ≤ K*W
  leave : ∀ j, |(k j:ℝ)-y| ≤ K*W
  loss : ∀ j, ∃ m : ℝ, Maximum (whole N X) (price f j) ↑m ∧
    m - ((s j + (L j).centered v) + (t j + (R j).centered v) + v*N) ≤ D
  apart : ∀ c, IsLayer none c → before 0 ≤ c → c ≤ entrance r (u,(y:ℝ)) →
    (L false).site c ≠ (L true).site c

variable {X Y X₀ Y₀ : AxisZ} {v N r W C C₀ C₁ K b D u lo hi : ℝ} {F : Set ℤ}
  {f : Rewards} {L R : Bool → History} {i k : Bool → ℤ} {s t : Bool → ℝ} {y : ℤ}

theorem OldWitness.evidence {A : ℝ} (h : OldWitness v N r W K C D u y X f L R i k s t)
    (hx : Cutting X) (hy : Cutting Y) (hag : AgreeOff lo hi F X Y)
    (hX : Scale v r W b K C₀ X₀) (hsX : SeenFrom u y X₀ X)
    (hY : Scale v r W b K C₀ Y₀) (hsY : SeenFrom u y Y₀ Y) (hC₀ : 0 ≤ C₀)
    (hr : Room N r (u,(y:ℝ))) (h1 : u-r/2 ≤ lo) (hab : lo ≤ hi) (h2 : hi ≤ u+3*r/2)
    (hF : ∀ x ∈ F, |(x:ℝ)-y| ≤ A*W) (hK : A*W+1 ≤ K*W) (hD : 0 ≤ D)
    (hquiet : ∀ w, ¬ Launch Y (u-2*r) w) (hat : Reached N Y f)
    (hC : C ≤ C₁) (hC' : C₀ ≤ C₁) (hb : 2*D + 4*(C₀*b) ≤ C₁*b) :
    Evidence v N r b W C₁ (u,(y:ℝ)) Y f := by
  have hr0 := hr.pos
  have hj (j) : ∃ M, Bridge v N r b W C₁ (u,(y:ℝ)) Y f j (L j) M (R j) (i j) (k j) := by
    obtain ⟨m,hm,hl⟩ := h.loss j
    obtain ⟨m',hm'⟩ := hat j
    have hG := (h.pieces j).max_le hx hy hag hX hsX hY hsY hC₀ hr h1 hab h2 hF hK
      (h.enter j) (h.leave j) hm hm' hl hD
    have hq := ((h.pieces j).move hag (show u-2*r ≤ lo by linarith)
      (show hi ≤ u+2*r by linarith)).mono hX.width hC
    exact hq.bridge hY hsY (h.enter j) (h.leave j) hm' hG hC' (by linarith)
  choose M hM using hj
  exact evidence_of hy hr hquiet hM h.apart

end TetrominoDeposition.Exchange
