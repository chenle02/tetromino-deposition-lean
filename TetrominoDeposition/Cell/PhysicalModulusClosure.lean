/-
Le Chen. B09 PhysicalModulus closure from B08 lower power ratio, FixedTailBounds
IntervalPenalty, main block path bounds and the bins and strong tail clauses.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusStrong
public import TetrominoDeposition.Cell.PhysicalModulusMainBlock
public import TetrominoDeposition.Cell.PhysicalScaleRatioClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

universe u

open Graphical Endgame PhysicalScaleRatio

namespace PhysicalModulus

lemma exists_pen_C₀ {c_pen : ℝ} (hc_pen : 0 < c_pen) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ 2 ≤ c_pen * C₀ ∧
      4 * Real.exp (-(c_pen * C₀)) < 1 := by
  let L := max 2 (Real.log 4) + 1
  have hL2 : 2 ≤ L := by
    have h := le_max_left (2 : ℝ) (Real.log 4)
    dsimp [L]
    linarith
  have hLlog : Real.log 4 < L := by
    have h := le_max_right (2 : ℝ) (Real.log 4)
    dsimp [L]
    linarith
  let C₀ := max 1 (L / c_pen)
  have hC₀1 : 1 ≤ C₀ := le_max_left _ _
  have hLC : L ≤ c_pen * C₀ := by
    have hdiv : L / c_pen ≤ C₀ := le_max_right _ _
    have h := (div_le_iff₀ hc_pen).mp hdiv
    rw [mul_comm] at h
    exact h
  refine ⟨C₀, hC₀1, le_trans hL2 hLC, ?_⟩
  have harg : -(c_pen * C₀) < -Real.log 4 := by linarith
  have hexp : Real.exp (-(c_pen * C₀)) < Real.exp (-Real.log 4) :=
    Real.exp_lt_exp.mpr harg
  have heval : Real.exp (-Real.log 4) = (1 : ℝ) / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    norm_num
  rw [heval] at hexp
  linarith

end PhysicalModulus

open PhysicalModulus

theorem physicalModulus : TetrominoDeposition.Cell.PhysicalModulus.{u} := by
  intro α hα v B hB hFT hSS
  have hBcopy := hB
  have hFTcopy := hFT
  obtain ⟨hBpos, _hcont, hmono, _htend, _hinv, hsqrt⟩ := hB
  obtain ⟨_hdir, t₀_FT, C_pen, c_pen, hCp, hc_pen, hFTtail⟩ := hFT
  obtain ⟨a_low, c_low, t₀_low, ha_low, hc_low, ht₀_low1, hLow⟩ :=
    physicalScaleLowerRatio.{u} α hα v B hBcopy hFTcopy hSS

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
      [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits),
      MarkedClocks α P N M → IntervalPenalty P N M (v 0) B t₀ C_pen c_pen := by
    intro Ω _instMS P _instP N M hM
    obtain ⟨hIP0, _hrisk, _hflat⟩ := hFTtail Ω P N M hM
    intro t ht z u hu
    exact hIP0 t (le_trans ht₀FT_le ht) z u hu

  refine ⟨a, c_out, C, t₀, θ, C₁, ha, ha14, hc_out_pos, hCpos, ht₀1, hθ, hC₁pos, ?_, ?_⟩
  · exact strong_from_bins (v0 := v 0) hBpos hc_low ha_low ht0_low hLow ht₀1 hc_out_pos hθ hCpos hC₁pos
      (fun Ω _instMS P _instP N M hM =>
        bins_clause hM hBpos hmono hsqrt (hIP_of Ω P N M hM) ht₀ hC₀1 hCp hKe hq
          hKZpos hKZ_R hc_low ha haa ht0_low hLow hθ hθcz hcR hrowAC₁' hC₁1 hC8)
  · intro Ω _instMS P _instP N M hM
    obtain ⟨F, hFA, hFB, hFC, hFD⟩ :=
      main_block_F hM hBpos hmono hsqrt (hIP_of Ω P N M hM) ht₀ hC₀1 hCp hKe hq
        hc_low ha haa ht0_low hLow hKZpos hCpos hc_out_pos hKZ_R hKZ_M hcR hcM hc_tail hC_tail
    refine Exists.intro F (And.intro hFA (And.intro hFB (And.intro hFC ?_)))
    intro z w D hD
    have hBins_z := (bins_clause hM hBpos hmono hsqrt (hIP_of Ω P N M hM) ht₀ hC₀1 hCp hKe hq
      hKZpos hKZ_R hc_low ha haa ht0_low hLow hθ hθcz hcR hrowAC₁' hC₁1 hC8)
    refine (hFD z w D hD).mono (fun ω hω => ?_)
    intro x y q cs hRoute hyz
    have hR := hω x y q cs hRoute hyz
    exact And.intro hR.1 (And.intro hR.2 hBins_z)

end TetrominoDeposition.Cell
