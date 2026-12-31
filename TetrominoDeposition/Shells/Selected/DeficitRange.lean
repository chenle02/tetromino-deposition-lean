/-
Le Chen. The minimum comes from an attained score and obeys the single-bin penalty. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.DeficitRadius
public import TetrominoDeposition.Shells.Diameter.InsertGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Diameter (slab panel)

variable {a t v q B c C z : ℝ} {X : AxisZ} {g : ℤ → ℝ} {J : Set ℤ} {i : ℤ}

private lemma slab_cost {p : History} (h : slab a t X p) (v : ℝ) :
    p.cost v = v*t - p.reward := by
  have ht : p.duration = t := by
    rw [History.duration,h.2.1,h.2.2]
    exact add_sub_cancel_left a t
  rw [History.cost,ht]

lemma deficit_least (hg : ∀ j, Greatest (slab a t X) j (g j))
    (hq : ∃ j ∈ J, q = g j) (hu : ∀ j ∈ J, g j ≤ q) (v : ℝ) :
    LeastCost (fun p => slab a t X p ∧ p.start ∈ J) v ↑(v*t - q) := by
  obtain ⟨j,hj,rfl⟩ := hq
  obtain ⟨p,hp,hp',he⟩ := (hg j).1
  refine .inr ⟨p,⟨hp,hp'.symm ▸ hj⟩,?_,?_⟩
  · rw [slab_cost hp,he]
  · rintro p' ⟨hh,hh'⟩
    rw [slab_cost hp,slab_cost hh,← he]
    exact sub_le_sub_left ((hg p'.start).2 ⟨p',hh,rfl,rfl⟩ |>.trans (hu _ hh')) _

lemma deficit_bin (hB : 0 < B) (hJ : Short J (deficit_radius c C*B^2)) (hi : i ∈ J)
    (hg : ∀ j, Greatest (panel a t X) j (g j))
    (hq : ∃ j ∈ J, q = g j)
    (hz : ∀ p, panel a t X p → (p.start:ℝ) ∈ Ico ((i:ℝ)-B^2/2) ((i:ℝ)-B^2/2+B^2) →
      |(p.displacement:ℝ)|/(2*B^2) - z ≤ p.cost v/B) :
    -((v*t-q)/B) ≤ z := by
  obtain ⟨j,hj,rfl⟩ := hq
  obtain ⟨p,hp,hp',he⟩ := (hg j).1
  have hh := (hJ.2.2.2 j hj i hi).trans
    (mul_le_mul_of_nonneg_right (show deficit_radius c C ≤ 1/4 from min_le_left _ _) (sq_nonneg B))
  have h₁ := hz p hp (by
    rw [hp']
    constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,sq_pos_of_pos hB])
  rw [History.cost,Diameter.panel_duration_gain hp,← he] at h₁
  linarith only [h₁,div_nonneg (abs_nonneg (p.displacement:ℝ)) (show 0 ≤ 2*B^2 by positivity)]

end TetrominoDeposition.Shells.Selected
