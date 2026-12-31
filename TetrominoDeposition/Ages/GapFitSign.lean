/-
Le Chen. Choosing a sign of the fitted slope at each record time. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapLower
public import TetrominoDeposition.Ages.GapSigns
public import TetrominoDeposition.Ages.GapPenaltyDef
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

variable {β η : ℝ} {pos : Bool}

def signSet (n : ℕ) (β : ℝ) (pos : Bool) : Set (Profile ℝ) :=
  {P | if pos then β < Y.S n P else Y.S n P < -β}

lemma sign_exists [IsProbabilityMeasure ν] (hs : 2*β ≤ ν.real {P | β < |Y.S n P|}) :
    ∃ pos : Bool, β ≤ ν.real (Y.signSet n β pos) := by
  have hu : {P | β < |Y.S n P|} ⊆ Y.signSet n β true ∪ Y.signSet n β false := by
    intro P h
    change β < |Y.S n P| at h
    rcases lt_abs.mp h with hn|hn
    · exact Or.inl hn
    right
    change Y.S n P < -β
    linarith only [hn]
  have he := hs.trans ((measureReal_mono hu).trans (measureReal_union_le _ _))
  rcases le_or_gt β (ν.real (Y.signSet n β true)) with h|h
  · exact ⟨true,h⟩
  exact ⟨false,by linarith only [he,h]⟩

include G in
lemma sign_le {P : Profile ℝ} {x y : ℤ} (hs : P ∈ Y.signSet n β pos)
    (h : if pos then y ≤ x else x ≤ y) :
    β*Y.H n*|(x:ℝ)-y| ≤ Y.S n P*((x:ℝ)-y)*Y.H n := by
  have hH : 0 < Y.H n := G.H_pos (Y.one n)
  cases pos
  · have hxy : (x:ℝ)-y ≤ 0 := sub_nonpos.mpr (Int.cast_le.mpr h)
    rw [abs_of_nonpos hxy,mul_right_comm β,mul_neg,← neg_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_right
      (show Y.S n P < -β from hs).le hxy) hH.le
  · have hxy : 0 ≤ (x:ℝ)-y := sub_nonneg.mpr (Int.cast_le.mpr h)
    rw [abs_of_nonneg hxy,mul_right_comm β]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show β < Y.S n P from hs).le hxy) hH.le

def penaltyLevel (n : ℕ) (β ε d : ℝ) := Y.time n*X.speed 0 + ε*Y.B n - β*Y.H n*d

def costly (n : ℕ) (A ε δ : ℝ) : Set (Profile ℝ × Ω) :=
  Y.testBad n A (ε/4) δ ∪ {z | ε/4*Y.B n < Y.gain n z}

end GapRow

end Diagram

end TetrominoDeposition.Ages
