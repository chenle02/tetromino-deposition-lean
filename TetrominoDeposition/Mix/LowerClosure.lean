/- Le Chen. The lower half of T:single-variance in physical time, and
T:single-variance from the gain for sets of prices. Book, T:uniform-lower. -/
module

public import TetrominoDeposition.Mix.LowerFirst
public import TetrominoDeposition.Mix.LogLower
public import TetrominoDeposition.Mix.PowerClosure
public import TetrominoDeposition.Mix.BandPhysical
public import TetrominoDeposition.Endgame.TtOrderClosure
public import TetrominoDeposition.Mix.GoodChangeProof
public import TetrominoDeposition.Mix.RoughTouchProof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Mix

open Ages (Diagram)

universe v

/-- **The lower half in physical time.** For α t below the first age `ExitBand` is enough; above
it, Jensen and a division by α. The proof is that of `lower_of`, without the logarithms. -/
theorem lower_of_first (hl : UniformFirst.{v}) (hb : ExitBand.{v}) : PowerLower.{v} := by
  obtain ⟨c, s₀, hc, hs₀, h⟩ := hl
  have hr : 0 < √(1 + s₀) := Real.sqrt_pos.2 (by linarith)
  refine ⟨min (c ^ 2) (1 / √(1 + s₀)), lt_min (by positivity) (by positivity), ?_⟩
  intro α Ω _ P _ N B hm H hH t
  obtain ⟨m, hv⟩ := early_variance hb α P hm hH t
  refine ⟨m, ?_⟩
  have ha : 0 ≤ (α : ℝ) := α.2.1
  have ht : (0:ℝ) ≤ t := t.coe_nonneg
  have hs : 0 ≤ (α : ℝ) * t := mul_nonneg ha ht
  have hs1 : 0 < 1 + (α : ℝ) * t := by linarith
  have hq1 : 0 < √(1 + (α : ℝ) * t) := Real.sqrt_pos.2 hs1
  rcases le_or_gt s₀ ((α : ℝ) * t) with hlt | hlt
  · have hp : 0 < (α : ℝ) * t := by linarith
    have hα : 0 < (α : ℝ) := by
      rcases ha.eq_or_lt with e | e
      · rw [← e, zero_mul] at hp
        exact absurd hp (lt_irrefl 0)
      · exact e
    let X : Diagram Ω := ⟨α, hα, P, inferInstance, N, B, hm⟩
    obtain ⟨m₂, e₂⟩ := score_variance X hH t m
    have h₁ := pow_le_pow_left₀ (by positivity) (h Ω X (α * t) hlt) 2
    have h₂ := h₁.trans ((fluct_variance X _ m₂).trans_eq e₂)
    have h₃ : (((α : ℝ) * t) ^ ((1:ℝ)/4)) ^ 2 = √((α : ℝ) * t) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, Real.sqrt_eq_rpow]
      norm_num
    rw [mul_pow, h₃] at h₂
    change c ^ 2 * √((α : ℝ) * t) ≤ α * variance (fun ω => (H ω 0 t : ℝ)) P at h₂
    have h₄ : (α : ℝ) * (t / √(1 + (α : ℝ) * t)) ≤ √((α : ℝ) * t) := by
      rw [← mul_div_assoc, div_le_iff₀ hq1]
      calc (α : ℝ) * t = √((α : ℝ) * t) * √((α : ℝ) * t) := (Real.mul_self_sqrt hs).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
    refine le_of_mul_le_mul_left (le_trans ?_ h₂) hα
    calc _ = min (c ^ 2) (1 / √(1 + s₀)) * ((α : ℝ) * (t / √(1 + (α : ℝ) * t))) := by ring
      _ ≤ _ := by gcongr; exact min_le_left _ _
  · have h₂ : √(1 + (α : ℝ) * t) ≤ √(1 + s₀) := Real.sqrt_le_sqrt (by linarith)
    refine le_trans ?_ hv
    calc _ ≤ 1 / √(1 + s₀) * t / √(1 + (α : ℝ) * t) := by gcongr; exact min_le_right _ _
      _ = t / √(1 + (α : ℝ) * t) / √(1 + s₀) := by field_simp
      _ ≤ t / √(1 + (α : ℝ) * t) / √(1 + (α : ℝ) * t) := by gcongr
      _ = _ := by rw [div_div, Real.mul_self_sqrt hs1.le]

/-- **Unit L1.** The lower half of T:single-variance from the gain for sets of prices. -/
theorem lowerSupply : LowerSupply.{v} := fun h =>
  ⟨Lower.first_of_gain h,lower_of_first (Lower.first_of_gain h) exitBand⟩

/-- **T:single-variance** from its two halves. -/
theorem single_of_halves (hu : PowerUpper.{v}) (hl : PowerLower.{v}) : SingleVariance.{v} := by
  obtain ⟨C,γ,hC,hγ,hu⟩ := hu
  obtain ⟨c,hc,hl⟩ := hl
  refine ⟨min c C,C,γ,lt_min hc hC,min_le_right _ _,hγ,fun α => ⟨(Endgame.flat_exists α).1,?_⟩⟩
  intro Ω _ P _ N B hm
  obtain ⟨H,hH⟩ := (Endgame.flat_exists α).2 Ω P N B hm
  refine ⟨H,hH,fun t => ?_⟩
  obtain ⟨m,h₁⟩ := hl α Ω P N B hm H hH t
  refine ⟨m,le_trans ?_ h₁,(hu α Ω P N B hm H hH t).2⟩
  have : (0:ℝ) ≤ t := t.coe_nonneg
  gcongr
  exact min_le_left _ _

/-- **T:single-variance** from the gain for sets of prices alone. -/
theorem single_of_gain (h : UniformSetGain.{v}) : SingleVariance.{v} :=
  single_of_halves powerUpper (lowerSupply h).2

/-- The unit B5 in one line: the gain near a tie, the rough touches and the split. -/
theorem setGainSupply : SetGainSupply.{v} :=
  fun t r => setGainSplit goodChangeGain (roughTouchSupply t r)

/-- **T:single-variance** from the touch time and the range. -/
theorem single_of_touch (t : UniformTouchTime.{v}) (r : UniformRange.{v}) : SingleVariance.{v} :=
  single_of_gain (setGainSupply t r)

end TetrominoDeposition.Mix
