/-
Le Chen. The bounds of steps 2 to 4 on the sticky clock.
-/
module

public import TetrominoDeposition.Mix.ScoreCompare
public import TetrominoDeposition.Ages.ScoreSupplyVelocity
public import TetrominoDeposition.Cell.CellTiltClosure
public import TetrominoDeposition.Cell.ReachClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell Ages

variable {S : Type*} [MeasurableSpace S] {u U r s θ : ℝ}

lemma gain_pos (hU : 0 ≤ U) : 1 ≤ stickyGain U := by
  unfold stickyGain; linarith [Real.exp_pos 1]

lemma scaled_slope (X : Diagram S) (hu : |u| ≤ U) : √(X.α : ℝ) * |u / X.d| ≤ U := by
  have hd : 0 < √(X.α : ℝ) := X.d_pos
  change √(X.α : ℝ) * |u / √(X.α : ℝ)| ≤ U
  rwa [abs_div, abs_of_pos hd, mul_div_cancel₀ _ hd.ne']

lemma drift_eq (X : Diagram S) : X.drift = X.d * ((1 - (X.α : ℝ)) / X.α) := rfl

lemma score_site (X : Diagram S) (s u : ℝ) (y : ℤ) (ω : S) :
    X.score 0 s u y ω = X.d * scoreProfile X.N X.B (u / X.d) (s / X.α) ω y - X.drift * s := by
  rw [Diagram.score, ScoreSupply.window]
  rfl

lemma sticky_bond (X : Diagram S) (u s : ℝ) (y : ℤ) :
    Integrable (X.gradient 0 s u y) X.law ∧
      (∫ ω, |X.gradient 0 s u y ω| ∂X.law) ≤ 4 * (Real.exp 1 + 1) + |u| := by
  have hi := bond_int (cell_inputs X.clocks) (initialWindow (X.physical s)) (u / X.d) y
  have hb := bond_sqrt X.clocks X.pos (X.physical s) y (u / X.d)
  have hu := scaled_slope X (le_refl |u|)
  have e : X.gradient 0 s u y = fun ω => X.d *
      bond (sampleScores X.N (marks ∘ X.B) ω) (initialWindow (X.physical s)) (u / X.d) y := by
    funext ω
    rw [Diagram.gradient, ScoreSupply.window]
    rfl
  rw [e]
  refine ⟨hi.const_mul _, ?_⟩
  simp only [abs_mul, abs_of_pos X.d_pos]
  rw [integral_const_mul]
  exact hb.trans (by linarith)

lemma sticky_mean (X : Diagram S) (hu : |u| ≤ U) (hr : 0 ≤ r) (hrs : r ≤ s) :
    0 ≤ X.mean s u - X.mean r u ∧ X.mean s u - X.mean r u ≤ stickyGain U * (s - r) := by
  have ha := X.pos
  have hd := X.d_pos
  have hq : X.d ^ 2 = (X.α : ℝ) := Real.sq_sqrt ha.le
  obtain ⟨h₁, h₂⟩ := mean_window X.clocks ha (scaled_slope X hu) 0
    (div_nonneg hr ha.le) (div_le_div_of_nonneg_right hrs ha.le)
  rw [ScoreSupply.mean_eq, ScoreSupply.mean_eq]
  change (1 - (X.α : ℝ)) * (s / X.α - r / X.α) ≤
    ScoreSupply.avg X s u - ScoreSupply.avg X r u at h₁
  change ScoreSupply.avg X s u - ScoreSupply.avg X r u ≤
    (1 - (X.α : ℝ) + stickyGain U * X.d) * (s / X.α - r / X.α) at h₂
  have k₁ := mul_le_mul_of_nonneg_left h₁ hd.le
  have k₂ := mul_le_mul_of_nonneg_left h₂ hd.le
  have e₁ : X.d * ((1 - (X.α : ℝ)) * (s / X.α - r / X.α)) = X.drift * (s - r) := by
    rw [drift_eq]; ring
  have e₂ : X.d * ((1 - (X.α : ℝ) + stickyGain U * X.d) * (s / X.α - r / X.α)) =
      X.drift * (s - r) + stickyGain U * (s - r) := by
    have : X.d * X.d / (X.α : ℝ) = 1 := by rw [← sq, hq, div_self ha.ne']
    rw [drift_eq]
    linear_combination stickyGain U * (s - r) * this
  rw [e₁] at k₁
  rw [e₂] at k₂
  constructor <;> linarith

lemma sticky_moment (X : Diagram S) (hU : 0 ≤ U) (hu : |u| ≤ U) (hs : 0 ≤ s)
    (hθ : |θ| ≤ 1 / (2 * stickyGain U)) (y : ℤ) :
    let Y := fun ω => Real.exp (θ * (X.score 0 s u y ω - X.mean s u))
    Integrable Y X.law ∧
      (∫ ω, Y ω ∂X.law) ≤ Real.exp ((1 + stickyGain U ^ 2) * θ ^ 2 * s) := by
  intro Y
  have ha := X.pos
  have hd := X.d_pos
  have hq : X.d ^ 2 = (X.α : ℝ) := Real.sq_sqrt ha.le
  have hD := zero_lt_one.trans_le (gain_pos hU)
  let m := ScoreSupply.avg X s u
  let Z := fun ω => scoreProfile X.N X.B (u / X.d) (s / X.α) ω y
  have hm : readMean X.law X.N X.B (u / X.d) (fun f => f y) (s / X.α) = m :=
    site_mean X.clocks (u / X.d) measurable_id y (s / X.α)
  have hz := score_moment (θ := θ * X.d) X.clocks ha (scaled_slope X hu) hU (by
    change |θ * X.d| * (stickyGain U / X.d) ≤ 1 / 2
    rw [abs_mul, abs_of_pos hd]
    have := (le_div_iff₀ (by positivity : 0 < 2 * stickyGain U)).mp hθ
    calc |θ| * X.d * (stickyGain U / X.d) = |θ| * stickyGain U := by field_simp
      _ ≤ _ := by linarith) y (div_nonneg hs ha.le)
  rw [hm] at hz
  have hi : Integrable (fun ω => Real.exp (θ * X.d * Z ω)) X.law :=
    score_exp_int (cell_inputs X.clocks) .output (u / X.d) y (s / X.α).toNNReal (θ * X.d)
  have hY : Y = fun ω => Real.exp (-(θ * X.d * m)) * Real.exp (θ * X.d * Z ω) := by
    funext ω
    simp only [Y]
    rw [score_site, ScoreSupply.mean_eq, ← Real.exp_add]
    congr 1
    simp only [Z, m]
    ring
  rw [hY]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  have : X.d ^ 2 / (X.α : ℝ) = 1 := by rw [hq, div_self ha.ne']
  linear_combination (1 + stickyGain U ^ 2) * θ ^ 2 * s * this

/-- The four properties of the speed that hold at every slope. -/
lemma sticky_speed (X : Diagram S) :
    ConvexOn ℝ Set.univ X.speed ∧ (∀ u w : ℝ, |X.speed u - X.speed w| ≤ |u - w|) ∧
      (∀ u : ℝ, X.speed (-u) = X.speed u ∧ |u| ≤ X.speed u) ∧
      X.speed 0 ≤ 1 + 8 * (Real.exp 1 + 1) := by
  have ha := X.pos
  have hd := X.d_pos
  have hq : X.d ^ 2 = (X.α : ℝ) := Real.sq_sqrt ha.le
  obtain ⟨-, -, -, hc, -, hv⟩ := (cellTilt.2.2 X.α ha).2 S X.law X.N X.B X.clocks
  obtain ⟨-, hl, hf⟩ := cellReach.2 X.α ha S X.law X.N X.B X.clocks
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩, fun u w => ?_, fun u => ⟨?_, ?_⟩, ?_⟩
  · have h := hc.2 (mem_univ (x / X.d)) (mem_univ (y / X.d)) ha hb hab
    simp only [smul_eq_mul, Diagram.speed] at h ⊢
    rw [show a * (x / X.d) + b * (y / X.d) = (a * x + b * y) / X.d by ring] at h
    have := div_le_div_of_nonneg_right h hd.le
    refine (sub_le_sub_right this _).trans_eq ?_
    linear_combination X.drift * hab
  · simp only [Diagram.speed]
    rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    refine (hl _ _).trans_eq ?_
    rw [← sub_div, abs_div, abs_of_pos hd, ← hq]
    field_simp
  · simp only [Diagram.speed]
    rw [neg_div, (hv _).1]
  · have := div_le_div_of_nonneg_right (hf (u / X.d)) hd.le
    simp only [Diagram.speed]
    refine le_trans (le_of_eq ?_) (sub_le_sub_right this _)
    rw [drift_eq, abs_div, abs_of_pos hd, ← hq]
    field_simp
    ring
  · refine le_of_tendsto (ScoreSupply.speed X 0).2 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have h := (sticky_mean X (abs_zero (α := ℝ)).le le_rfl hs.le).2
    have h₀ : X.mean 0 0 = 0 := by rw [ScoreSupply.mean_eq, ScoreSupply.avg_zero]; simp
    rw [h₀, sub_zero, sub_zero] at h
    rw [div_le_iff₀ hs]
    refine h.trans_eq ?_
    unfold stickyGain
    ring

end TetrominoDeposition.Mix
