/-
Le Chen. The simultaneous crossing bound at both neighbouring tilts. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GridCross
public import TetrominoDeposition.Ages.FullBox
public import TetrominoDeposition.Ages.GridTest
public import TetrominoDeposition.Ages.CrossBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u l r H η δ ξ : ℝ} {N : ℕ}

lemma grid_pair (h : LineInput.{v}) (hk : X.KernelInput) (ht : X.TestAt η u r l H)
    (hr : 0 ≤ r) (hl : 0 < l) (hH : 0 < H) (hN : 0 < N) (hδ : 0 ≤ δ)
    (hd : 9*δ < 1)
    (hp : X.OneSite r (u+l) (X.speed u+l*ξ) (65*(H/δ)) (3*δ))
    (hm : X.OneSite r (u-l) (X.speed u-l*ξ) (65*(H/δ)) (3*δ))
    (hb : 65*(H/δ) ≤ N*H) :
    X.GridBound u r l ξ (N*H) (crossCost δ N) := by
  intro e G hg hs F hF
  by_cases he : 0 ≤ e
  · have hw (i) (hi : i ∈ F) (j) (hj : j ∈ F) : (j:ℝ)-i ≤ N*(H/l) := by
      rw [← mul_div_assoc]
      exact hF _ hj _ hi
    have hB : 0 < (N:ℝ)*H := mul_pos (Nat.cast_pos.mpr hN) hH
    have hε : 3*δ ≤ 1/2 := by linarith only [hd]
    have h₁ := grid_cross h hk hp hB hb hε hr he hg hs
      (fun a => full_box h ht hr hl hH hN hp hm hb a F hw (.inl ⟨rfl,rfl⟩))
    have h₂ := grid_cross h hk hm hB hb hε hr he hg hs
      (fun a => full_box h ht hr hl hH hN hp hm hb a F hw (.inr ⟨rfl,rfl⟩))
    unfold crossAt crossCost
    rw [iUnion_union_distrib]
    exact (measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hem : IsEmpty ↥G := ⟨fun p => he ((hg p p.property).1.trans (hg p p.property).2)⟩
  rw [iUnion_of_empty,measureReal_empty]
  exact crossCost_nonneg hδ N

end Diagram

end TetrominoDeposition.Ages
