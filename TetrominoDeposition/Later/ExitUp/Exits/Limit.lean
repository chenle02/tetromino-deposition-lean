/-
Le Chen. Invert the limiting ratio at a moving first exit.
The auxiliary finite clock is used only on the eventual hit event.
-/
module

public import TetrominoDeposition.Later.ExitUp.Exits.First
import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Later.Crossover.Parts.Exits

open Graphical (Time)

variable {V : unitInterval → Time → ℝ} {U : Time → ℝ} {ε : ℝ}

/-- In the compact interval, convergence of the value determines the
time. Strict increase is needed only for the limiting function. -/
lemma invert_limit (hu : InitialShape U) {x : unitInterval → Time} {s : Time}
    (hs : s ∈ Ioo 0 exitWindow)
    (bound : ∀ᶠ α in 𝓝[>] (0 : unitInterval), x α ≤ exitWindow)
    (lim : Tendsto (fun α => varianceRatio U (x α)) (𝓝[>] 0) (𝓝 (varianceRatio U s))) :
    Tendsto x (𝓝[>] 0) (𝓝 s) := by
  have mono := increasing hu
  have mem : s ∈ Icc 0 exitWindow := ⟨hs.1.le,hs.2.le⟩
  rw [tendsto_order] at lim ⊢
  constructor
  · intro a ha
    have ma : a ∈ Icc 0 exitWindow := ⟨bot_le,ha.le.trans hs.2.le⟩
    filter_upwards [bound, lim.1 _ (mono ma mem ha)] with α hb lt
    exact lt_of_not_ge fun h => lt.not_ge (mono.monotoneOn ⟨bot_le,hb⟩ ma h)
  · intro b hb
    have mid := lt_min hb hs.2
    have mb : min b exitWindow ∈ Icc 0 exitWindow := ⟨bot_le,min_le_right _ _⟩
    filter_upwards [bound, lim.2 _ (mono mem mb mid)] with α hx lt
    refine lt_of_lt_of_le ?_ (min_le_left b exitWindow)
    exact lt_of_not_ge fun h => lt.not_ge (mono.monotoneOn mb ⟨bot_le,hx⟩ h)

lemma hit_limit (hc : RatioControl V U) (hu : InitialShape U) {s : Time}
    (he : 0 < ε) (he' : ε ≤ 1/4000) (hs : Root U ε s) :
    Tendsto (fun α : unitInterval => ENNReal.ofReal (α : ℝ) * bandExit (V α) ε)
      (𝓝[>] 0) (𝓝 (s : ℝ≥0∞)) := by
  let x (α : unitInterval) := (bandExit (V α) ε).toNNReal * unitInterval.toNNReal α
  have hit := eventual_hit hc hu he he'
  have facts : ∀ᶠ α in 𝓝[>] (0 : unitInterval), x α ≤ exitWindow ∧
      varianceRatio (V α) (x α / unitInterval.toNNReal α) = varianceRatio U s ∧
      (x α : ℝ≥0∞) = ENNReal.ofReal (α : ℝ) * bandExit (V α) ε := by
    filter_upwards [hit, self_mem_nhdsWithin] with α h ha
    have hp : 0 < unitInterval.toNNReal α := ha
    obtain ⟨t,-,ht,et,eq⟩ := h
    have e : x α = t * unitInterval.toNNReal α := by
      unfold x
      rw [et, ENNReal.toNNReal_coe]
    rw [e, mul_div_cancel_right₀ _ hp.ne', eq, hs.2.1, et]
    refine ⟨(le_div_iff₀ hp).mp ht, rfl, ?_⟩
    rw [mul_comm t, ENNReal.coe_mul, ← unitInterval.coe_toNNReal α, ENNReal.ofReal_coe_nnreal]
  have lim : Tendsto (fun α => varianceRatio U (x α)) (𝓝[>] 0) (𝓝 (varianceRatio U s)) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [facts, Metric.tendstoUniformlyOn_iff.mp (hc.2.2.1 exitWindow) δ hδ]
      with α h near
    exact h.2.1 ▸ near (x α) ⟨bot_le,h.1⟩
  have hx := invert_limit hu hs.1 (facts.mono fun _ h => h.1) lim
  exact ((ENNReal.continuous_coe.tendsto s).comp hx).congr' (facts.mono fun _ h => h.2.2)

lemma lower_bound (hc : RatioControl V U) (hu : InitialShape U) (he : 0 < ε) :
    ∀ᶠ α : unitInterval in 𝓝[>] (0 : unitInterval),
      (exitWindow : ℝ≥0∞) ≤ ENNReal.ofReal (α : ℝ) * lowerExit (V α) ε := by
  filter_upwards [protected_interval hc hu he, self_mem_nhdsWithin] with α safe ha
  have hp : 0 < unitInterval.toNNReal α := ha
  have lower : ((exitWindow / unitInterval.toNNReal α : Time) : ℝ≥0∞) ≤ lowerExit (V α) ε := by
    refine le_sInf ?_
    rintro _ ⟨u,⟨-,hu'⟩,rfl⟩
    exact ENNReal.coe_le_coe.mpr (le_of_not_ge fun le => hu'.not_gt (safe u le))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left lower (bot_le :
    0 ≤ ENNReal.ofReal (α : ℝ)))
  rw [← unitInterval.coe_toNNReal α, ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul,
    mul_div_cancel₀ _ hp.ne']

end TetrominoDeposition.Later.Crossover.Parts.Exits
