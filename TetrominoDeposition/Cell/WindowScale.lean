/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.WindowTarget
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped Topology

/-- Use a common small positive parameter for the time fraction
and the final tolerance. The width fraction is half d times that parameter. -/
lemma choose_width {d v ε : ℝ} (hd : 0 < d) (hε : 0 < ε) (u : ℝ) :
    ∃ β δ : ℝ, 0 < β ∧ 0 < δ ∧ δ < 1 ∧ δ < d*β ∧
      (v+β)*(1+β) + |u| * δ < v+ε := by
  let f := fun r : ℝ => (v+r)*(1+r) + |u| * (d*r/2)
  have ef : f 0 < v+ε := by simp [f,hε]
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous (fun r : ℝ => d*r/2) := by fun_prop
  have h₁ := (hf.tendsto 0).eventually (gt_mem_nhds ef)
  have h₂ := (hg.tendsto 0).eventually (gt_mem_nhds (show d*0/2 < 1 by norm_num))
  have h₃ : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨β,hβ,e,g⟩ := (h₃.and ((h₁.and h₂).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨β,d*β/2,hβ,by positivity,g,half_lt_self (mul_pos hd hβ),e⟩

lemma width_le {δ : ℝ} (hδ : 0 ≤ δ) (T : ℕ) :
    (⌊δ*T⌋₊ : ℝ) ≤ δ*T := Nat.floor_le (by positivity)

lemma total_le {β : ℝ} (hβ : 0 < β) (T : ℕ) :
    (T : ℝ) + ⌊β*T⌋₊ ≤ (1+β)*T := by
  rw [add_mul,one_mul]
  exact add_le_add_right (width_le hβ.le T) _

end TetrominoDeposition.Cell
