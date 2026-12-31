/-
Le Chen. Mesh size and exponential cutoff at fixed tolerance. Book, Chapter 16
(E:tt-strip).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinementTarget
public import TetrominoDeposition.Cell.PhysicalScaleRatioPenaltyOne

@[expose] public section
noncomputable section

open Filter Topology

namespace TetrominoDeposition.Cell.PhysicalConfinement

/-- Fix the mesh for both the deterministic drift and the modulus of motion. -/
lemma small_mesh {γ c A L ζ : ℝ} (hg : 0 < γ) (hz : 0 < ζ) :
    ∃ d : ℕ, 1 / (4:ℝ)^d ≤ ζ ∧ ((A+L)/c)*(2 / (4:ℝ)^d)^γ ≤ ζ := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)
  have h₁ : Tendsto (fun d : ℕ => 1 / (4:ℝ)^d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  have h₂ : Tendsto (fun d : ℕ => 2 / (4:ℝ)^d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  have h₃ := (((Real.continuous_rpow_const hg.le).tendsto 0).comp h₂).const_mul ((A+L)/c)
  simp only [Real.zero_rpow hg.ne',mul_zero] at h₃
  obtain ⟨d,hd,hd'⟩ := ((h₁.eventually (gt_mem_nhds hz)).and
    (h₃.eventually (gt_mem_nhds hz))).exists
  exact ⟨d,hd.le,hd'.le⟩

lemma small_tail {C c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ C * Real.exp (-(c*A)) ≤ ε :=
  PhysicalScaleRatio.exists_large_exp_bound hc he

end TetrominoDeposition.Cell.PhysicalConfinement
