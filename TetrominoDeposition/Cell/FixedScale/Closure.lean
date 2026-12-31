/-
Le Chen. T:fixed-scale, proof. The norms of the height difference at the scale B are
`flatSize`, the variance against B² is `fixedVariance`, and the exponents come from
T:mix-order: both exponents of the speed are 2 and both exponents of the variance are 2/3.
This is not the route of the book, which proves the theorem before T:mix-order. Statement.
-/
module

public import TetrominoDeposition.Cell.FixedScaleTarget
import TetrominoDeposition.Cell.FixedComparison.Order
import TetrominoDeposition.Cell.FixedScale.Limits
import TetrominoDeposition.Cell.FixedSpaceSize
import TetrominoDeposition.Cell.FixedVarianceClosure
import TetrominoDeposition.Mix.MixOrder
import TetrominoDeposition.Speed.StrictSpeedClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell

open Graphical Shells.Variables PhysicalScale FixedScale

universe u

/-- **T:fixed-scale**, without hypotheses: at every fraction 0 < α ≤ 1 and on clock spaces of every
universe. -/
theorem fixedScale : FixedScale.{u} := by
  intro α hα
  obtain ⟨v, B, cv, sp, ft, tp, t₁, ht₁, size⟩ := flatSize.{u} α hα
  have hg : StrictSpeedGain v := Speed.strictSpeedGainSupply.{u} α hα v cv
  obtain ⟨hv, hlip⟩ := commonVelocity_props cv
  obtain ⟨c, C, t₂, hc, hC, ht₂, use⟩ := fixedVariance α v B hα sp.2.2.2.1 ft.1 tp
  obtain ⟨models, c₁, C₁, -, -, hc₁, hcC, -, -, rate, -⟩ := Mix.mixOrder.{u}
  have hC₁ : 0 < C₁ := hc₁.trans hcC
  -- the variance against B²
  have two : ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (M : S → Bits), MarkedClocks α P N M →
      ∀ H : S → ℤ → ℝ≥0 → ℕ, FlatSolution P N M H → ∀ t : ℝ≥0, t₂ ≤ (t : ℝ) →
        MemLp (fun ω => (H ω 0 t : ℝ)) 2 P ∧
          c * B t ^ 2 ≤ variance (fun ω => (H ω 0 t : ℝ)) P ∧
          variance (fun ω => (H ω 0 t : ℝ)) P ≤ C * B t ^ 2 := by
    intro S _ P _ N M hm H hH t ht
    simpa only [Real.toNNReal_coe] using (use S P N M hm).2 H hH t ht
  -- the variance against t^(2/3)
  have order : ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (M : S → Bits), MarkedClocks α P N M →
      ∀ H : S → ℤ → ℝ≥0 → ℕ, FlatSolution P N M H → ∀ᶠ t : ℝ≥0 in atTop,
        c₁ * (2 : ℝ) ^ (-(1 / 3) : ℝ) * (t : ℝ) ^ (2 / 3 : ℝ) ≤
            variance (fun ω => (H ω 0 t : ℝ)) P ∧
          variance (fun ω => (H ω 0 t : ℝ)) P ≤
            C₁ * (α : ℝ) ^ (-(1 / 3) : ℝ) * (t : ℝ) ^ (2 / 3 : ℝ) := by
    intro S _ P _ N M hm H hH
    filter_upwards [eventually_ge_atTop 1] with t ht
    obtain ⟨-, lo, up⟩ := rate α S P N M hm H hH t
    obtain ⟨r₁, r₂⟩ := rate_order hα α.2.2 (show (1 : ℝ) ≤ t by exact_mod_cast ht)
    rw [mul_assoc, mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left r₁ hc₁.le).trans lo,
      up.trans (mul_le_mul_of_nonneg_left r₂ hC₁.le)⟩
  have hk₁ : 0 < c₁ * (2 : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
  have hK₁ : 0 < C₁ * (α : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
  -- the speed gain has order x², read on one space
  have gain : ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ᶠ x : ℝ in 𝓝[>] 0,
      k * x ^ 2 ≤ kappa v x ∧ kappa v x ≤ K * x ^ 2 := by
    obtain ⟨S, _, P, _, N, M, hm⟩ := (models α).1
    obtain ⟨H, hH⟩ := ((models α).2.2.1 S P N M hm).1
    refine FixedComparison.gain_of_order (c := √c) (C := √C) (t₀ := t₂) hv
      (kappa_continuous hlip) hg sp (Real.sqrt_pos.2 hc) (Real.sqrt_pos.2 hC) (by linarith)
      (fun t ht => ?_) ⟨_, _, hk₁, hK₁, order S P N M hm H hH⟩
    rw [Real.sq_sqrt hc.le, Real.sq_sqrt hC.le]
    exact (two S P N M hm H hH t ht).2
  obtain ⟨k, K, hk, -, hκ⟩ := gain
  obtain ⟨inf₁, sup₁⟩ := both_limits (gain_exponent hk hκ)
  choose! a A ha hA norms using size
  let m := |Real.log c| + |Real.log C|
  let n := fun q : ℝ => |Real.log (a q / max 1 √C)| + |Real.log (A q / min 1 √c)|
  refine ⟨v, B, cv, fun t ht => ⟨sp.1 t ht, sp.2.2.2.2.1 t ht⟩,
    fun t b ht hb e => FixedComparison.scale_unique hv hg ht hb (sp.1 t ht) e
      (sp.2.2.2.2.1 t ht),
    2, 2, inf₁, sup₁, by norm_num, le_rfl, by norm_num,
    fun ε => max t₂ (Real.exp (m / ε)),
    fun q ε => max (max t₁ t₂) (Real.exp (n q / ε)), ?_⟩
  intro S _ P _ N M hm H hH V
  have pos : ∀ t : ℝ≥0, t₂ ≤ (t : ℝ) → 0 < B t ∧ 0 < V t := by
    intro t ht
    have hb : 0 < B t := sp.1 t (by linarith)
    exact ⟨hb, (by positivity : 0 < c * B t ^ 2).trans_le (two S P N M hm H hH t ht).2.1⟩
  have lim : Tendsto (fun t : ℝ≥0 => Real.log (V t) / Real.log t) atTop (𝓝 (2 / 3)) :=
    log_ratio hk₁ (NNReal.tendsto_coe_atTop.2 tendsto_id) (order S P N M hm H hH)
  obtain ⟨inf₂, sup₂⟩ := both_limits lim
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε t ht
    obtain ⟨h₂, h₃⟩ := max_le_iff.1 ht
    obtain ⟨mem, lo, up⟩ := two S P N M hm H hH t h₂
    obtain ⟨hb, hV⟩ := pos t h₂
    exact ⟨mem, hV, hb, (log_between hc (by positivity) lo up).trans (log_late hε h₃)⟩
  · intro q hq ε hε t ht d hd X Y
    obtain ⟨h₁₂, h₃⟩ := max_le_iff.1 ht
    obtain ⟨h₁, h₂⟩ := max_le_iff.1 h₁₂
    obtain ⟨-, lo, up⟩ := two S P N M hm H hH t h₂
    obtain ⟨hb, hV⟩ := pos t h₂
    obtain ⟨int, low, high⟩ := norms q hq S P N M hm H hH t h₁ d hd
    have q0 : 0 < q := by linarith
    have hd0 : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
    have s0 : 0 < min √(d : ℝ) (B t) := lt_min hd0 hb
    have aq := ha q hq
    have Aq := hA q hq
    have w0 : 0 < min 1 √c := lt_min one_pos (Real.sqrt_pos.2 hc)
    have W0 : 0 < max 1 √C := lt_max_of_lt_left one_pos
    obtain ⟨r₁, r₂⟩ := min_root hd0.le hb.le hc.le hC.le lo up
    have e : √(min (d : ℝ) (V t)) = min √(d : ℝ) √(V t) := Real.sqrt_monotone.map_min
    have meas : AEStronglyMeasurable (X d) P := by
      have cast : ∀ i : ℤ, Measurable fun ω => (H ω i t : ℝ) := fun i =>
        measurable_from_top.comp (hH.1 i t).1
      exact ((cast 0).sub (cast d)).aestronglyMeasurable
    refine ⟨?_, (mul_pos aq s0).trans_le low, hV, ?_⟩
    · refine (integrable_norm_rpow_iff meas (ENNReal.ofReal_pos.2 q0).ne'
        ENNReal.ofReal_ne_top).1 ?_
      simpa only [ENNReal.toReal_ofReal q0.le, Real.norm_eq_abs] using int
    · refine (log_between (c := a q / max 1 √C) (C := A q / min 1 √c) (by positivity) ?_ ?_
        ?_).trans (log_late hε h₃)
      · exact Real.sqrt_pos.2 (lt_min (by exact_mod_cast hd) hV)
      · refine le_trans ?_ low
        rw [e, div_mul_eq_mul_div, div_le_iff₀ W0, mul_assoc, mul_comm (min _ (B t))]
        exact mul_le_mul_of_nonneg_left r₂ aq.le
      · refine high.trans ?_
        rw [e, div_mul_eq_mul_div, le_div_iff₀ w0, mul_assoc, mul_comm (min _ (B t))]
        exact mul_le_mul_of_nonneg_left r₁ Aq.le
  · rw [inf₂]; norm_num
  · rw [sup₂]; norm_num

end TetrominoDeposition.Cell
