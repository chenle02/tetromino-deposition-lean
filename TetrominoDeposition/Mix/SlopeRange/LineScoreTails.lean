/-
Uniform physical `lineScore` tail on an arbitrary window `⟨(s₀, t₀)⟩` at physical slope
`u / X.d` and physical deviation `r`, with decay rate in sticky units free of `α`. Derived
from `window_law` (window score law depends only on physical duration), the mean identity
for `X.mean p u`, and `score_tail_at_le`.
-/
module

public import TetrominoDeposition.Mix.SlopeRange.WindowTails
public import TetrominoDeposition.Ages.ScoreSupplyClock

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell Ages

lemma mean_sticky_eq_lineScore {S : Type*} [MeasurableSpace S] (X : Diagram S) (u p : ℝ)
    (w : Window) (hw : w = initialWindow (X.physical p)) :
    X.mean p u = X.d * (∫ ω, lineScore (X.N ω) (marks (X.B ω)) 0 w .output (u / X.d) ∂X.law) -
      X.drift * p := by
  have hw0 : w = X.slab 0 p := by
    rw [hw]
    apply Subtype.ext
    simp [Diagram.slab, moveWindow, initialWindow, Diagram.physical]
  rw [Diagram.mean]
  have hfun : (fun ω => X.score 0 p u 0 ω) =
      fun ω => X.d * lineScore (X.N ω) (marks (X.B ω)) 0 w .output (u / X.d) - X.drift * p := by
    funext ω
    rw [Diagram.score, hw0]
  rw [hfun]
  have hint : Integrable (fun ω => lineScore (X.N ω) (marks (X.B ω)) 0 w .output (u / X.d)) X.law :=
    (lineScore_mean (cell_inputs X.clocks) 0 w .output (u / X.d)).1
  rw [integral_sub (hint.const_mul X.d) (integrable_const _), integral_const_mul, integral_const]
  simp

lemma lineScore_window_tail_uniform {S : Type*} [MeasurableSpace S] (X : Diagram S)
    {U u r : ℝ} (hU : 0 ≤ U) (hu : |u| ≤ U) (s₀ t₀ : Time) (hst : s₀ ≤ t₀)
    (hTpos : (0 : ℝ) < ((t₀ - s₀ : Time) : ℝ)) (hr : 0 ≤ r) (y : ℤ) :
    X.law.real {ω | r ≤ |lineScore (X.N ω) (marks (X.B ω)) y ⟨(s₀, t₀), hst⟩ .output (u / X.d) -
      ∫ ω, scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) 0 (t₀ - s₀) ω ∂X.law|} ≤
      2 * Real.exp (-(1 / (4 * (1 + stickyGain U) ^ 2)) *
        min (r ^ 2 / ((t₀ - s₀ : Time) : ℝ)) (X.d * r)) := by
  have hd : 0 < X.d := X.d_pos
  have hα : 0 < (X.α : ℝ) := X.pos
  have hd2 : X.d ^ 2 = (X.α : ℝ) := Real.sq_sqrt X.pos.le
  let T : Time := t₀ - s₀
  let p : ℝ := (X.α : ℝ) * (T : ℝ)
  have hTpos' : (0 : ℝ) < (T : ℝ) := hTpos
  have hp : 0 < p := by
    dsimp [p]
    positivity
  have hphysical : X.physical p = T := by
    apply NNReal.coe_injective
    have hpnn : 0 ≤ p / (X.α : ℝ) := by dsimp [p]; positivity
    change (((p / (X.α : ℝ)).toNNReal : Time) : ℝ) = (T : ℝ)
    rw [Real.coe_toNNReal _ hpnn]
    dsimp [p]
    exact mul_div_cancel_left₀ _ hα.ne'
  have hws : X.slab 0 p = initialWindow T := by
    have h0 : X.physical 0 = 0 := by simp [Diagram.physical]
    apply Subtype.ext
    simp only [Diagram.slab, moveWindow, initialWindow, h0, add_zero, zero_add]
    rw [hphysical]
  let φ : ℝ → ℝ := fun x => X.d * x - X.drift * p
  have hφ : Measurable φ := by fun_prop
  have hlaw := SpatialTest.window_law X.clocks hst y (u / X.d)
  have hTid : t₀ - s₀ = T := rfl
  rw [hTid] at hlaw
  have hcomp := hlaw.comp hφ
  let m : ℝ := ∫ ω, scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) 0 T ω ∂X.law
  have hmean : X.mean p u = X.d * m - X.drift * p := by
    have hm := mean_sticky_eq_lineScore X u p (initialWindow T) (by rw [hphysical])
    have hm0 : (∫ ω, lineScore (X.N ω) (marks (X.B ω)) 0 (initialWindow T) .output (u / X.d) ∂X.law) =
        m := rfl
    rw [hm0] at hm
    exact hm
  let B : Set ℝ := {x | X.d * r ≤ |x - X.mean p u|}
  have hB : MeasurableSet B := by
    unfold B
    measurability
  have hset1 : {ω : S | φ (lineScore (X.N ω) (marks (X.B ω)) y ⟨(s₀, t₀), hst⟩ .output (u / X.d)) ∈ B} =
      {ω | r ≤ |lineScore (X.N ω) (marks (X.B ω)) y ⟨(s₀, t₀), hst⟩ .output (u / X.d) - m|} := by
    ext ω
    simp only [B, Set.mem_ofPred_eq]
    have hsub : φ (lineScore (X.N ω) (marks (X.B ω)) y ⟨(s₀, t₀), hst⟩ .output (u / X.d)) -
        X.mean p u =
        X.d * (lineScore (X.N ω) (marks (X.B ω)) y ⟨(s₀, t₀), hst⟩ .output (u / X.d) - m) := by
      rw [hmean]
      dsimp [φ]
      ring
    rw [hsub, abs_mul, abs_of_pos hd]
    exact ⟨fun h => le_of_mul_le_mul_left h hd, fun h => mul_le_mul_of_nonneg_left h hd.le⟩
  have hfun2 : ∀ ω : S, φ (scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) 0 T ω) =
      X.score 0 p u 0 ω := by
    intro ω
    simp only [φ, scoreFromZero, Diagram.score, Function.comp_def]
    rw [hws]
  have hset2 : {ω : S | φ (scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) 0 T ω) ∈ B} =
      {ω | X.d * r ≤ |X.score 0 p u 0 ω - X.mean p u|} := by
    ext ω
    simp only [B, Set.mem_ofPred_eq]
    rw [hfun2 ω]
  have hmeas : X.law.real {ω : S | φ (lineScore (X.N ω) (marks (X.B ω)) y ⟨(s₀, t₀), hst⟩ .output (u / X.d)) ∈ B} =
      X.law.real {ω : S | φ (scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) 0 T ω) ∈ B} :=
    congrArg ENNReal.toReal (hcomp.measure_mem_eq hB)
  have hp_eq : (X.d * r) ^ 2 / p = r ^ 2 / (T : ℝ) := by
    have hTne : (T : ℝ) ≠ 0 := ne_of_gt hTpos'
    have hdq : X.d ^ 2 ≠ 0 := pow_ne_zero 2 hd.ne'
    have hpleq : p = X.d ^ 2 * (T : ℝ) := by
      dsimp [p]
      rw [hd2]
    rw [hpleq, mul_pow]
    field_simp [hdq, hTne]
  have htail := score_tail_at_le X hU hu hp (mul_nonneg hd.le hr) 0
  rw [hp_eq] at htail
  have hTid2 : ((t₀ - s₀ : Time) : ℝ) = (T : ℝ) := rfl
  rw [hTid2] at htail
  have hmeas' : X.law.real {ω : S | φ (lineScore (X.N ω) (marks (X.B ω)) y ⟨(s₀, t₀), hst⟩ .output (u / X.d)) ∈ B} =
      X.law.real {ω : S | φ (scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) 0 T ω) ∈ B} := hmeas
  calc X.law.real {ω : S | r ≤ |lineScore (X.N ω) (marks (X.B ω)) y ⟨(s₀, t₀), hst⟩ .output (u / X.d) -
        ∫ ω, scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) 0 (t₀ - s₀) ω ∂X.law|}
      = X.law.real {ω | r ≤ |lineScore (X.N ω) (marks (X.B ω)) y ⟨(s₀, t₀), hst⟩ .output (u / X.d) - m|} := rfl
    _ = X.law.real {ω : S | φ (lineScore (X.N ω) (marks (X.B ω)) y ⟨(s₀, t₀), hst⟩ .output (u / X.d)) ∈ B} :=
        congrArg (fun E => X.law.real E) hset1.symm
    _ = X.law.real {ω : S | φ (scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) 0 T ω) ∈ B} := hmeas'
    _ = X.law.real {ω | X.d * r ≤ |X.score 0 p u 0 ω - X.mean p u|} :=
        congrArg (fun E => X.law.real E) hset2
    _ ≤ 2 * Real.exp (-(1 / (4 * (1 + stickyGain U) ^ 2)) * min (r ^ 2 / (T : ℝ)) (X.d * r)) := htail
end TetrominoDeposition.Mix
