/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. The three estimates with
one set of constants before the clocks. Adapted from Cell.PhysicalModulusTarget and
Cell.PhysicalModulusClosure.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofStrong

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Modulus

open Cell Endgame Function Cell.PhysicalScaleRatio Cell.PhysicalModulus
open scoped ENNReal Classical

universe u

/-- One nonnegative common bound for the range and each pair of cuts,
and the exponential moment of the objective over a window. -/
def Estimates (v B : ℝ → ℝ) : Prop :=
    ∃ a c C t₀ θ₀ C₁ : ℝ, 0 < a ∧ a ≤ 1 / 4 ∧ 0 < c ∧ 0 < C ∧ 1 ≤ t₀ ∧ 0 < θ₀ ∧ 0 < C₁ ∧
      (∀ (τ q : ℝ), 0 < τ → 0 < q → ∃ Cs ts : ℝ, 0 < Cs ∧ 1 ≤ ts ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          ∀ (z : ℝ) (w D : Time), ts ≤ (D : ℝ) → ∃ H : Ω → ℝ,
            Measurable H ∧
            (∀ᵐ ω ∂P, ∀ u : ℝ, u ∈ modObjSet (N ω) Upright.M w D (v 0) (B (D : ℝ)) τ z →
              u ≤ H ω) ∧
            (∫⁻ ω, ENNReal.ofReal (Real.exp (q * H ω)) ∂P) ≤ ENNReal.ofReal Cs) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        ∃ F : ℝ → Time → Time → (Counts × Marks) → ℝ,
          (∀ z w D, Measurable (F z w D)) ∧
          (∀ (z : ℝ) (w D : Time), ∀ ω, 0 ≤ F z w D (modSlab (N ω) Upright.M w (w + D))) ∧
          (∀ (h : ℝ), 1 ≤ h → ∀ (z : ℝ) (w D : Time), t₀ ≤ (D : ℝ) →
            P.real {ω | h < F z w D (modSlab (N ω) Upright.M w (w + D))} ≤
              C * Real.exp (-(c * h))) ∧
          (∀ (z : ℝ) (w D : Time), t₀ ≤ (D : ℝ) →
            ∀ᵐ ω ∂P, ∀ (x y q : ℤ) (cs : List ℤ),
              Route (N ω) Upright.M w y (Ioc w (w + D)) cs x q →
              |(y : ℝ) - z| ≤ (B (D : ℝ)) ^ 2 →
              (∀ (r : Time) (e : Bool) (p : ℤ), r ∈ Icc w (w + D) →
                modCutPos (N ω) Upright.M w (w + D) cs x y q r e p →
                ((q : ℝ) - (D : ℝ) * (v 0)) / B (D : ℝ) +
                    c * (|(p : ℝ) - (y : ℝ)| / (B (D : ℝ)) ^ 2) ≤
                  F z w D (modSlab (N ω) Upright.M w (w + D))) ∧
              (∀ (r₁ r₂ : Time) (e₁ e₂ : Bool) (p₁ p₂ : ℤ),
                r₁ ∈ Icc w (w + D) → r₂ ∈ Icc w (w + D) →
                modBackAge w D r₁ ≤ modBackAge w D r₂ →
                modCutPos (N ω) Upright.M w (w + D) cs x y q r₁ e₁ p₁ →
                modCutPos (N ω) Upright.M w (w + D) cs x y q r₂ e₂ p₂ →
                ((q : ℝ) - (D : ℝ) * (v 0)) / B (D : ℝ) +
                    c * (|(p₂ : ℝ) - (p₁ : ℝ)| /
                      ((B (D : ℝ)) ^ 2 *
                        ((modBackAge w D r₂ - modBackAge w D r₁ + 1) / (D : ℝ)) ^ a)) ≤
                  F z w D (modSlab (N ω) Upright.M w (w + D))) ∧
          (∀ (m : ℕ), 1 ≤ m → ∀ (w d Dtot : Time), t₀ ≤ (d : ℝ) →
            (Dtot : ℝ) = (m : ℝ) * (d : ℝ) → ∀ τ : ℝ, 0 < τ →
            τ * (B (d : ℝ) / B (Dtot : ℝ)) ≤ c / 2 → ∀ z : ℝ,
            ∃ H : Ω → ℝ, Measurable H ∧
              (∀ᵐ ω ∂P, ∀ u : ℝ, u ∈ modObjSet (N ω) Upright.M w Dtot (v 0) (B (Dtot : ℝ)) τ z →
                u ≤ H ω) ∧
              (∫⁻ ω, ENNReal.ofReal
                (Real.exp ((θ₀ / (B (d : ℝ) / B (Dtot : ℝ))) * H ω)) ∂P) ≤
                ENNReal.ofReal (C * (m : ℝ) * C₁ ^ m)))

theorem estimates {v B : ℝ → ℝ} (data : Data.{u} v B) : Estimates.{u} v B := by
  obtain ⟨hBpos, _, hmono, _, _, hsqrt⟩ := data.scale
  obtain ⟨t₀_FT, C_pen, c_pen, hCp, hc_pen, hFTtail⟩ := data.tail
  obtain ⟨a_low, c_low, t₀_low, ha_low, hc_low, ht₀_low1, hLow⟩ := data.lower

  let a := min a_low (1 / 4)
  have ha : 0 < a := lt_min ha_low (by norm_num)
  have ha14 : a ≤ 1 / 4 := min_le_right _ _
  have haa : a ≤ a_low := min_le_left _ _

  let t₀ := max (max t₀_FT t₀_low) 1
  have ht₀1 : 1 ≤ t₀ := le_max_right _ _
  have ht₀ : 0 < t₀ := by linarith
  have ht₀FT_le : t₀_FT ≤ t₀ := le_trans (le_max_left t₀_FT t₀_low) (le_max_left _ 1)
  have ht0_low : t₀_low ≤ t₀ :=
    le_trans (le_max_right t₀_FT t₀_low) (le_max_left _ 1)

  obtain ⟨C₀, hC₀1, hKe, hq⟩ := exists_pen_C₀ hc_pen
  have hC₀0 : 0 < C₀ := by linarith
  have hKexp : 0 < c_pen * C₀ := by linarith

  let KZ := max (max (modKR C₀ c_low t₀ (v 0) a B) (modKM C₀ c_low t₀ (v 0) a B)) 1
  have hKZpos : 0 < KZ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKZ_R : modKR C₀ c_low t₀ (v 0) a B ≤ KZ :=
    le_trans (le_max_left _ _) (le_max_left _ 1)
  have hKZ_M : modKM C₀ c_low t₀ (v 0) a B ≤ KZ :=
    le_trans (le_max_right _ _) (le_max_left _ 1)

  let cz := zTailc c_pen C₀ KZ
  have hcz : 0 < cz := zTailc_pos hKexp hKZpos
  let θ := min (cz / 2) 1
  have hθ : 0 < θ := lt_min (by linarith) one_pos
  have hθcz : θ < zTailc c_pen C₀ KZ :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith : cz / 2 < zTailc c_pen C₀ KZ)

  let c_out := min (min (absC 2) (absC (modKxM c_low a t₀))) (min (zTailc c_pen C₀ KZ) 1)
  have habs2 : 0 < absC 2 := absC_pos (by norm_num)
  have habsM : 0 < absC (modKxM c_low a t₀) :=
    absC_pos (modKxM_pos hc_low ht₀)
  have hc_out_pos : 0 < c_out := lt_min (lt_min habs2 habsM) (lt_min hcz one_pos)
  have hcR : c_out ≤ absC 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hcM : c_out ≤ absC (modKxM c_low a t₀) :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hc_tail : c_out ≤ zTailc c_pen C₀ KZ :=
    le_trans (min_le_right _ _) (min_le_left _ _)

  let C := max (zTailC C_pen c_pen C₀ KZ) 8
  have hCpos : 0 < C := lt_of_lt_of_le (zTailC_pos hCp hq) (le_max_left _ 8)
  have hC_tail : zTailC C_pen c_pen C₀ KZ ≤ C := le_max_left _ _
  have hC8 : 8 ≤ C := le_max_right _ _

  let rowA := modBinsRowA C_pen c_pen C₀ KZ θ
  have hrowA_pos : 0 < rowA := by
    have hκ : 0 < θ * (absC 2 / 2) :=
      mul_pos hθ (div_pos habs2 (by norm_num))
    have hD0 : 0 < expMomentBound (zTailC C_pen c_pen C₀ KZ) (zTailc c_pen C₀ KZ) θ :=
      expMomentBound_pos (zTailC_pos hCp hq) hθ hθcz
    exact binsRowA_pos hκ hD0

  let C₁ := max 1 rowA
  have hC₁1 : 1 ≤ C₁ := le_max_left _ _
  have hC₁pos : 0 < C₁ := by linarith
  have hrowAC₁ : rowA ≤ C₁ := le_max_right _ _
  have hrowAC₁' : modBinsRowA C_pen c_pen C₀ KZ θ ≤ C₁ := hrowAC₁

  have hIP_of : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts),
      Clocks P N → WindowTail P N (v 0) B t₀ C_pen c_pen := by
    intro Ω _instMS P _instP N hM
    have hIP0 := hFTtail Ω P N hM
    intro t ht z u hu
    exact hIP0 t (le_trans ht₀FT_le ht) z u hu

  refine ⟨a, c_out, C, t₀, θ, C₁, ha, ha14, hc_out_pos, hCpos, ht₀1, hθ, hC₁pos, ?_, ?_⟩
  · exact strong_from_bins (v0 := v 0) hBpos hc_low ha_low ht0_low hLow ht₀1 hc_out_pos hθ hCpos hC₁pos
      (fun Ω _instMS P _instP N hM =>
        bins_clause hM hBpos hmono hsqrt (hIP_of Ω P N hM) ht₀ hC₀1 hCp hKe hq
          hKZpos hKZ_R hc_low ha haa ht0_low hLow hθ hθcz hcR hrowAC₁' hC₁1 hC8)
  · intro Ω _instMS P _instP N hM
    obtain ⟨F, hFA, hFB, hFC, hFD⟩ :=
      main_block_F hM hBpos hmono hsqrt (hIP_of Ω P N hM) ht₀ hC₀1 hCp hKe hq
        hc_low ha haa ht0_low hLow hKZpos hCpos hc_out_pos hKZ_R hKZ_M hcR hcM hc_tail hC_tail
    refine Exists.intro F (And.intro hFA (And.intro hFB (And.intro hFC ?_)))
    intro z w D hD
    have hBins_z := (bins_clause hM hBpos hmono hsqrt (hIP_of Ω P N hM) ht₀ hC₀1 hCp hKe hq
      hKZpos hKZ_R hc_low ha haa ht0_low hLow hθ hθcz hcR hrowAC₁' hC₁1 hC8)
    refine (hFD z w D hD).mono (fun ω hω => ?_)
    intro x y q cs hRoute hyz
    have hR := hω x y q cs hRoute hyz
    exact And.intro hR.1 (And.intro hR.2 hBins_z)

end Modulus

end TetrominoDeposition.Sh.Upright.Ratios
