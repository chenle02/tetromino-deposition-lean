/-
Le Chen. Passing to the stationary squared width along complete blocks. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.LongCount
public import TetrominoDeposition.Ring.RelaxationClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped Topology

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ] {π : Measure (Surface L)}

lemma saturated_lower (ha : Admissible L μ) (hp : 0 < interactionMass μ)
    (hs : Stationary μ π) : Real.log (1+(L:ℝ)) / 32768 ≤ saturated π := by
  obtain ⟨g,hg,hm⟩ := atom_of_mass hp
  obtain ⟨hρ,hb⟩ := chance_bounds ha hm
  let q := 1 - resetChance L μ g
  have hq : 0 ≤ q := sub_nonneg.mpr (hb.trans (by norm_num))
  have ht : Tendsto (fun m : ℕ => 2 * rangeBound L μ * Real.sqrt (q^m) + saturated π)
      atTop (𝓝 (saturated π)) := by
    have he := (tendsto_pow_atTop_nhds_zero_of_lt_one hq (show q < 1 from sub_lt_self _ hρ))
    simpa only [Real.sqrt_zero,mul_zero,zero_add] using
      (he.sqrt.const_mul (2 * rangeBound L μ)).add_const (saturated π)
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop L] with m hl
  have hn : L^2 ≤ m*(2*L) := by
    rw [sq]
    exact Nat.mul_le_mul hl (by omega)
  have h := stream_iid L μ
  have lo := longCountLower L μ ha _ _ id h (m*(2*L)) hn
  have hi := width_count ha hs hg hm (m*(2*L))
  rw [blockError,Nat.mul_div_cancel _ (show 0 < 2*L by have := NeZero.pos L; omega)] at hi
  exact lo.trans (sub_le_iff_le_add.mp (abs_le.mp hi).2)

theorem equilibriumWidth : EquilibriumWidth := by
  intro L _ μ _ ha hp π hs
  obtain ⟨iw,ir,hw,hr⟩ := stationary_spread ha hp hs
  exact ⟨saturated_lower ha hp hs,hw,hr,iw,ir⟩

end TetrominoDeposition.Ring
