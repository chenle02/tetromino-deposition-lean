/-
Le Chen. Summability and the stationary variance rate. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.FlatRestart
public import TetrominoDeposition.Ring.InvariantClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped Topology

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ] {π : Measure (Surface L)}

lemma lag_summable (ha : Admissible L μ) (hp : 0 < interactionMass μ)
    (π : Measure (Surface L)) [IsProbabilityMeasure π] :
    Summable (lag (π.prod (streamLaw L μ)) delta) := by
  obtain ⟨g,hg,hm⟩ := atom_of_mass hp
  let ρ := resetChance L μ g
  obtain ⟨hr,hu⟩ := chance_bounds ha hm
  have hv : ρ ≤ 1/2 := hu.trans (by norm_num)
  have hl : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  let q := 1 - ρ/(4*(L:ℝ))
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hq' : q < 1 := sub_lt_self _ (div_pos hr (by positivity))
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq hq').mul_left 32) fun j => ?_
  rw [Real.norm_eq_abs]
  refine (restart_error ha hg hm π j).trans ?_
  have ha' := blockError_bounds L hr.le (show ρ ≤ 1 by linarith) j
  have hb : blockError L ρ j ^ 2 = (1-ρ)^(j/(2*L)) :=
    Real.sq_sqrt (pow_nonneg (by linarith) _)
  have he : blockError L ρ j ^ 2 ≤ blockError L ρ j :=
    by rw [sq]; exact mul_le_of_le_one_right ha'.1 ha'.2
  change 16 * (1-ρ)^(j/(2*L)) ≤ 32*q^j
  rw [← hb]
  have hx : blockError L ρ j ≤ 2*q^j := blockError_le_pow L hr hv j
  linarith only [he,hx]

lemma peakSum_limit (ha : Admissible L μ) (hp : 0 < interactionMass μ)
    [IsProbabilityMeasure π] (hs : Stationary μ π) :
    Tendsto (fun n : ℕ => variance (peakSum n) (π.prod (streamLaw L μ)) / n)
      atTop (𝓝 (lagRate (π.prod (streamLaw L μ)) delta)) :=
  lag_limit (delta_l2 ha π) (step_preserving hs) (delta_shift ha π) (lag_summable ha hp π)

end TetrominoDeposition.Ring
