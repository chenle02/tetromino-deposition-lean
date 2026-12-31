/-
Le Chen. Choose one physical age cutoff and one constant before the clock space.
-/
module

public import TetrominoDeposition.Cell.RecentClocksClosure.Slope
public import TetrominoDeposition.Ages.AgeProof
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.Recent

open Ages Graphical Endgame

universe u

/-- The older time is still in sticky units. This lets the same estimate
enter the stationary gradient transfer without any rounding of times. -/
lemma comparison {α : unitInterval} (hα : 0 < (α : ℝ)) {a γ : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hγ : 0 < γ) (age : AgeInput.{u} α a γ)
    {v B : ℝ → ℝ} (sc : PhysicalScaleProps v B) (dir : DirectionBounds.{u} α v B)
    {p k t₀ : ℝ} (hp : 0 < p) (hk : 0 < k)
    (lower : ∀ s t : ℝ, t₀ ≤ s → s ≤ t → k * (t/s)^p ≤ B t / B s) :
    ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧ AtFraction.{u} α fun X =>
      ∀ r : Time, M ≤ (r : ℝ) → ∀ t : ℝ, (X.α : ℝ)*r ≤ t →
        X.ageDistance 0 t ((X.α : ℝ)*r) ≤ X.d * (C / B r) := by
  obtain ⟨cap, hcap, horizons, _⟩ := conditionalAges α hα a ha γ hγ age
  obtain ⟨⟨line, _, _, _, _, tests⟩, _, _, _, _, inputs⟩ := age
  let θ := min (p/2) (1/8)
  have hθ : θ ∈ Ioo (0 : ℝ) (1/4) :=
    ⟨lt_min (by positivity) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have hθp : θ ≤ p := (min_le_left _ _).trans (half_le_self hp.le)
  obtain ⟨_, H, _, hH, hh⟩ := horizons θ hθ
  obtain ⟨s₀, D, c, _, hc, hd⟩ := dir
  obtain ⟨u₀, hu⟩ := eventually_atTop.1 (sc.2.2.2.1.eventually_ge_atTop 1)
  let M := max (max 1 (1 / (α : ℝ))) (max (max t₀ s₀) u₀)
  have hM : 1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hαM : 1 / (α : ℝ) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hm : max t₀ s₀ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBM (w : ℝ) (hw : M ≤ w) : 1 ≤ B w :=
    hu w ((le_max_right _ _).trans ((le_max_right _ _).trans hw))
  let d := Real.sqrt (α : ℝ)
  let L := 2 * d * Diagram.tailMomentConstant c D
  let A := (1+L) * M^θ / k
  have hd' : 0 < d := Real.sqrt_pos.mpr hα
  have hL : 0 < L := mul_pos (mul_pos zero_lt_two hd') (Diagram.tailMomentConstant_pos _ _)
  have hA : 0 < A := div_pos (mul_pos (by positivity)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _)) hk
  refine ⟨H * (d+A) / d, M, by positivity, hM, ?_⟩
  intro Ω _ X hX r hr t ht
  have hdx : X.d = d := by unfold Diagram.d d; rw [hX]
  have hr' : 0 < (r : ℝ) := zero_lt_one.trans_le (hM.trans hr)
  have hT : 1 ≤ (X.α : ℝ)*r := by
    rw [hX, mul_comm]
    exact (div_le_iff₀ hα).mp (hαM.trans hr)
  have hclock : MarkedClocks α X.law X.N X.B := hX ▸ X.clocks
  obtain ⟨vel, _, tails⟩ := hd Ω X.law X.N X.B hclock
  have htail (s w : ℝ) (hs : 1 ≤ s) (hsw : s ≤ w) (hw : M ≤ w) :
      X.fluct ((X.α : ℝ)*s) 0 ≤ L * B w := by
    let i : Time := ⟨s, zero_le_one.trans hs⟩
    let j : Time := ⟨w, zero_le_one.trans (hM.trans hw)⟩
    have h := fluct_le (X := X) (s := i) (q := (i : ℝ) * v 0) line hc
      (zero_lt_one.trans_le (hBM w hw))
      (tails j ((le_max_right _ _).trans (hm.trans hw)) i
        (show i ≤ j from NNReal.coe_le_coe.mp hsw))
    rw [hdx] at h
    exact h
  have bounds := (tests Ω X hX).2.2
  have speed := (inputs Ω X hX).2.1
  have h0 : |(0 : ℝ)| ≤ a := by simpa only [abs_zero] using ha.1.le
  have henv : X.envelope 0 θ ((X.α : ℝ)*r) ≤ A * B r :=
    envelope_le bounds ha.1 hθ.1 hθp hk hL.le hM hBM
      (fun w y hw => lower w y ((le_max_left _ _).trans (hm.trans hw))) htail hr hT
  have hs := slope_le speed hcap.1 (zero_lt_one.trans_le hT) (sc.1 _ hr') hA
    (Diagram.envelope_pos bounds h0 hT) henv (reference speed sc vel hr')
  have cmp := ((hh Ω X hX 0 h0).1 _ hT).2.2.2.2
  refine ((cmp t ht).2.trans (mul_le_mul_of_nonneg_left hs hH.le)).trans_eq ?_
  rw [hdx]
  field_simp

end TetrominoDeposition.Cell.Recent
