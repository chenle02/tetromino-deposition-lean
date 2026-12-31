/-
Le Chen. T:fixed-comparison, proof. The scale, its ratios and the two early bounds come from
one choice at each fraction, and the comparison at one time is `fixedVariance`. Book, Chapter
15. Statement.
-/
module

public import TetrominoDeposition.Cell.FixedComparisonTarget
import TetrominoDeposition.Cell.FixedComparison.Order
import TetrominoDeposition.Cell.Edge.Proof
import TetrominoDeposition.Cell.FixedVarianceClosure
import TetrominoDeposition.Cell.PowerUsesClosure
import TetrominoDeposition.Endgame.TtOrderThreeClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell

open Graphical Shells.Variables PhysicalScale

universe u

/-- **T:fixed-comparison**, without hypotheses: at every fraction 0 < α ≤ 1 and on clock spaces of
every universe. -/
theorem fixedComparison : FixedComparison.{u} := by
  intro α hα
  have band := savingBand Edge.edgeChord.{u} α hα
  have zero := zeroSlopeSaving Edge.edgeChord.{u} α hα
  obtain ⟨ps, lc⟩ := Endgame.slopes_cover α hα band
  obtain ⟨pc, lr, ip⟩ := Endgame.contacts_prices α hα ps lc
  have fm := Endgame.flat_moments α hα pc (Endgame.site_recovery α hα ps lc) lr lc
  obtain ⟨v, B, -, -, -, cv, sp, -, -, -, -, -, ft, tp, ratio, -⟩ :=
    Endgame.common_scale α hα fm ip zero
  have hg : StrictSpeedGain v := Speed.strictSpeedGainSupply.{u} α hα v cv
  obtain ⟨hv, hlip⟩ := commonVelocity_props cv
  obtain ⟨a, c₁, t₁, ha, hc₁, ht₁, hr⟩ := ratio
  obtain ⟨c₂, C, t₂, hc₂, hC, ht₂, use⟩ := fixedVariance α v B hα sp.2.2.2.1 ft.1 tp
  have hc : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have hT : 0 < max t₁ t₂ := lt_max_of_lt_left (by linarith)
  refine ⟨v, B, cv, fun t ht => ⟨sp.1 t ht, sp.2.2.2.2.1 t ht⟩,
    fun t b ht hb e => FixedComparison.scale_unique hv hg ht hb (sp.1 t ht) e
      (sp.2.2.2.2.1 t ht),
    a, min c₁ c₂, √C, max t₁ t₂, ha, hc, Real.sqrt_pos.2 hC, hT, ?_, ?_⟩
  · intro r t hrt ht
    have r0 : 0 < r := hT.trans_le hrt
    refine ⟨le_trans ?_ (hr r t ((le_max_left _ _).trans hrt) ht), sp.2.2.2.2.2 r t r0 ht⟩
    exact mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg (div_nonneg (r0.le.trans ht) r0.le) a)
  · intro S _ P _ N M hm H hH X V
    have main : ∀ t : ℝ≥0, max t₁ t₂ ≤ (t : ℝ) →
        MemLp (X t) 2 P ∧ min c₁ c₂ * B t ≤ (∫ ω, |X t ω - ∫ w, X t w ∂P| ∂P) ∧
          (∫ ω, |X t ω - ∫ w, X t w ∂P| ∂P) ≤ √(V t) ∧ √(V t) ≤ √C * B t := by
      intro t ht
      have h2 : t₂ ≤ (t : ℝ) := (le_max_right _ _).trans ht
      have hb : 0 < B t := sp.1 _ (hT.trans_le ht)
      have dev := ((use S P N M hm).1 t h2 0).2.1
      obtain ⟨mem, -, up⟩ := (use S P N M hm).2 H hH t h2
      rw [Real.toNNReal_coe] at mem up
      have ae : X t =ᵐ[P] scoreFromZero N (marks ∘ M) .output 0 0 t :=
        (flat_score hm hH).mono fun ω hω => hω 0 t
      have same : (∫ ω, |X t ω - ∫ w, X t w ∂P| ∂P) =
          ∫ ω, |scoreFromZero N (marks ∘ M) .output 0 0 t ω -
            ∫ w, scoreFromZero N (marks ∘ M) .output 0 0 t w ∂P| ∂P := by
        rw [integral_congr_ae ae]
        exact integral_congr_ae (ae.mono fun ω hω => by simp only [hω])
      refine ⟨mem, ?_, Real.le_sqrt_of_sq_le (FixedVariance.dev_sq mem), ?_⟩
      · rw [same]
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le).trans dev
      · refine (Real.sqrt_le_sqrt up).trans_eq ?_
        rw [Real.sqrt_mul hC.le, Real.sqrt_sq hb.le]
    have two : ∀ t : ℝ≥0, max t₁ t₂ ≤ (t : ℝ) →
        min c₁ c₂ ^ 2 * B t ^ 2 ≤ V t ∧ V t ≤ √C ^ 2 * B t ^ 2 := by
      intro t ht
      have hb : 0 < B t := sp.1 _ (hT.trans_le ht)
      obtain ⟨-, lo, mid, up⟩ := main t ht
      have hV : √(V t) ^ 2 = V t := Real.sq_sqrt (variance_nonneg (X t) P)
      rw [← mul_pow, ← mul_pow, ← hV]
      exact ⟨pow_le_pow_left₀ (by positivity) (lo.trans mid) 2,
        pow_le_pow_left₀ (Real.sqrt_nonneg _) up 2⟩
    exact ⟨main, FixedComparison.gain_of_order hv (kappa_continuous hlip) hg sp hc
      (Real.sqrt_pos.2 hC) hT two, FixedComparison.order_of_gain sp hc (Real.sqrt_pos.2 hC) two⟩

end TetrominoDeposition.Cell
