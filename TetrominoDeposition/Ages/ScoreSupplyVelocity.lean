/-
Le Chen. The speed bound and real-duration mean limit. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreSupplyClock

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages.ScoreSupply

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {p s t a u D z : ℝ}

abbrev ratio (X : Diagram Ω) (u : ℝ) :=
  meanRatio X.law X.N (marks ∘ X.B) .output (u / X.d) 0

lemma convert_ratio (X : Diagram Ω) (hp : 0 < p) (u : ℝ) :
    X.mean p u / p = ratio X u (X.physical p) / X.d - X.drift := by
  have hd := X.d_pos
  rw [mean_eq]
  change (X.d * avg X p u - X.drift * p) / p =
    avg X p u / (X.physical p : ℝ) / X.d - X.drift
  rw [clock X hp.le]
  field_simp

lemma speed (X : Diagram Ω) (u : ℝ) :
    (∀ p : ℝ, 0 ≤ p → X.mean p u ≤ p * X.speed u) ∧
      Tendsto (fun p => X.mean p u / p) atTop (𝓝 (X.speed u)) := by
  obtain ⟨hb, hl⟩ := (commonVelocity (cellLaw X.α) (cell_interacts X.pos) Ω X.law
    X.N (marks ∘ X.B) (cell_inputs X.clocks)).2.1 .output (u / X.d) 0
  constructor
  · intro p hp
    rcases hp.eq_or_lt with rfl | hp
    · simp [mean_eq, avg_zero]
    have ht : 0 < X.physical p := Real.toNNReal_pos.mpr (div_pos hp X.pos)
    have he := hb.1 (show ratio X u (X.physical p) ∈ ratio X u '' Ioi 0 from
      ⟨_, ht, rfl⟩)
    rw [mul_comm, ← div_le_iff₀ hp, convert_ratio X hp]
    exact sub_le_sub (div_le_div_of_nonneg_right he X.d_pos.le) le_rfl
  · have ht : Tendsto X.physical atTop atTop :=
      Real.tendsto_toNNReal_atTop.comp (tendsto_id.atTop_div_const X.pos)
    apply Tendsto.congr' _ (((hl.comp ht).div_const X.d).sub_const X.drift)
    exact (eventually_gt_atTop (0 : ℝ)).mono fun _ hp => (convert_ratio X hp u).symm

end TetrominoDeposition.Ages.ScoreSupply
