/-
Le Chen. L:power-segment (Chapter 15), from the slope bounds and the local cover:
`segmentFromCover`. The cover is the engine with the first scale dropped; the plain bound is
the sum of the engine at om = 1/2 over the radii. The power is D₂ = 2 D₁.
-/
module

public import TetrominoDeposition.Cell.PowerSegmentEngine

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Cell

open Graphical SpatialTest Traced

universe u

theorem segmentFromCover : SegmentFromCover.{u} := by
  intro α hα hs hL
  obtain ⟨D₁, hD₁, hE⟩ := segment_engine hα hs hL
  refine ⟨2 * D₁, by positivity, ?_, ?_⟩
  · -- the plain bound
    obtain ⟨C, c, hC, hc, hE⟩ := hE (1/2) (by norm_num) (by norm_num)
    obtain ⟨K, hK, M, hser⟩ := series_term C hC
    obtain ⟨K₂, hK₂, habs⟩ := absorb M (2 * K) (by positivity)
    have hc' : 0 < min c 1 := lt_min hc one_pos
    refine ⟨K₂, (min c 1)^2 / 2, hK₂, by positivity, ?_⟩
    intro t r hr hrt i δ hδ hδ1 Ω _ P _ N B hmc v
    obtain ⟨F, -, hF⟩ := hE t r hr hrt i δ hδ hδ1
    obtain ⟨hcov, hprob⟩ := hF Ω P N B hmc
    have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
    have hδD : 0 < δ^D₁ := Real.rpow_pos_of_pos hδ _
    have hδD1 : δ^D₁ ≤ 1 := Real.rpow_le_one hδ.le hδ1 hD₁.le
    have hy : 0 < min c 1 * δ^D₁ := by positivity
    have hy1 : min c 1 * δ^D₁ ≤ 1 :=
      (mul_le_mul (min_le_right c 1) hδD1 hδD.le zero_le_one).trans_eq (mul_one 1)
    let g : ℝ := K / (min c 1 * δ^D₁)^M * Real.exp (-(min c 1 * δ^D₁ * r))
    have hg : 0 ≤ g := by positivity
    have hterm : ∀ j : ℕ, P.real {ω | fieldOf (N ω) (B ω) ∈ F j} ≤ g * (1/2)^j := by
      intro j
      refine (hprob j).trans (le_trans ?_ (hser (min c 1 * δ^D₁) r hy r1 j))
      have hx : (0:ℝ) ≤ (2:ℝ)^j * r := by positivity
      have hxp : 0 ≤ ((2:ℝ)^j * r)^(1 - (1/2 : ℝ)) := Real.rpow_nonneg hx _
      have : min c 1 * δ^D₁ * (r + ((2:ℝ)^j * r)^(1 - (1/2 : ℝ))) ≤
          c * δ^D₁ * (r + ((2:ℝ)^j * r)^(1 - (1/2 : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left c 1) hδD.le)
          (by linarith)
      have hpos : 0 ≤ C * (1 + (2:ℝ)^j * r)^C := by
        have : (0:ℝ) ≤ 1 + (2:ℝ)^j * r := by linarith
        positivity
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg this)) hpos
    have hsum : Summable fun j : ℕ => g * ((1:ℝ)/2)^j := summable_geometric_two.mul_left g
    have hmeas : P {ω | Strayed (N ω) (B ω) v t r i δ} ≤ ENNReal.ofReal (2 * K /
        (min c 1 * δ^D₁)^M * Real.exp (-(min c 1 * δ^D₁ * r))) := by
      have hsub : {ω | Strayed (N ω) (B ω) v t r i δ} ≤ᵐ[P]
          ⋃ j, {ω | fieldOf (N ω) (B ω) ∈ F j} :=
        hcov.mono fun ω h hs => mem_iUnion.2 (h hs)
      calc P {ω | Strayed (N ω) (B ω) v t r i δ}
          ≤ P (⋃ j, {ω | fieldOf (N ω) (B ω) ∈ F j}) := measure_mono_ae hsub
        _ ≤ ∑' j, P {ω | fieldOf (N ω) (B ω) ∈ F j} := measure_iUnion_le _
        _ ≤ ∑' j : ℕ, ENNReal.ofReal (g * ((1:ℝ)/2)^j) := by
            refine tsum_le_tsum fun j => ?_
            rw [← ofReal_measureReal (measure_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal (hterm j)
        _ = ENNReal.ofReal (∑' j : ℕ, g * ((1:ℝ)/2)^j) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum).symm
        _ = ENNReal.ofReal (2 * K / (min c 1 * δ^D₁)^M *
              Real.exp (-(min c 1 * δ^D₁ * r))) := by
            rw [tsum_mul_left, tsum_geometric_two]
            congr 1
            simp only [g]; ring
    have hfin : P {ω | Strayed (N ω) (B ω) v t r i δ} ≠ ⊤ := measure_ne_top _ _
    have hp1 : (P {ω | Strayed (N ω) (B ω) v t r i δ}).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P)
        (s := {ω | Strayed (N ω) (B ω) v t r i δ}))
      simpa using this
    have hp2 : (P {ω | Strayed (N ω) (B ω) v t r i δ}).toReal ≤
        2 * K / (min c 1 * δ^D₁)^M * Real.exp (-(min c 1 * δ^D₁ * r)) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hres := habs (min c 1 * δ^D₁) r _ hy hy1 (by linarith) hp1 hp2
    have e : δ^(2 * D₁) = (δ^D₁)^2 := by
      rw [mul_comm, Real.rpow_mul hδ.le]
      exact_mod_cast Real.rpow_natCast (δ^D₁) 2
    have e' : (min c 1 * δ^D₁)^2 * r / 2 = (min c 1)^2 / 2 * δ^(2 * D₁) * r := by
      rw [e]; ring
    rw [e'] at hres
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hres
  · -- the cover
    intro om hom hom1
    obtain ⟨C, c, hC, hc, hE⟩ := hE om hom hom1
    refine ⟨C, c, hC, hc, ?_⟩
    intro t r hr hrt i δ hδ hδ1 R
    obtain ⟨F, hloc, hF⟩ := hE t r hr hrt i δ hδ hδ1
    refine ⟨F, hloc, ?_⟩
    intro Ω _ P _ N B hmc v
    obtain ⟨hcov, hprob⟩ := hF Ω P N B hmc
    refine ⟨hcov, fun j => (hprob j).trans ?_⟩
    have r0 : (0:ℝ) ≤ r := NNReal.coe_nonneg r
    have hx : (0:ℝ) ≤ (2:ℝ)^j * r := by positivity
    have hxp : 0 ≤ ((2:ℝ)^j * r)^(1 - om) := Real.rpow_nonneg hx _
    have hδD : 0 < δ^D₁ := Real.rpow_pos_of_pos hδ _
    have hδ2 : δ^(2 * D₁) ≤ δ^D₁ :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
    have hexp : c * δ^(2 * D₁) * ((2:ℝ)^j * r)^(1 - om) ≤
        c * δ^D₁ * (r + ((2:ℝ)^j * r)^(1 - om)) := by
      have h₁ : c * δ^(2 * D₁) ≤ c * δ^D₁ := mul_le_mul_of_nonneg_left hδ2 hc.le
      have h₂ := mul_le_mul_of_nonneg_right h₁ hxp
      have h₃ : 0 ≤ c * δ^D₁ * r := by positivity
      linarith
    have hpos : 0 ≤ C * (1 + (2:ℝ)^j * r)^C := by
      have : (0:ℝ) ≤ 1 + (2:ℝ)^j * r := by linarith
      positivity
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hexp)) hpos

end TetrominoDeposition.Cell
