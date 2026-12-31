/-
Le Chen. A part of L:mix-a53: the mean of the free score from zero over
the duration t is below t g by an amount between c A and C A, with constants common to all
fractions. The deviation from below (E:mix-13) and the tails (E:mix-10) are at the age t, and
m successive scores of the age t compare it with the age m t. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ContenderTarget
public import TetrominoDeposition.Mix.PowerRatioTarget
public import TetrominoDeposition.Mix.LowerMeet
public import TetrominoDeposition.Mix.EarlyMomentsClosure
public import TetrominoDeposition.Mix.ScoreSticky
public import TetrominoDeposition.Shells.Selected.DeficitBlocks
public import TetrominoDeposition.Shells.Selected.DeficitCompare
public import TetrominoDeposition.Shells.Selected.DeficitMoment
public import TetrominoDeposition.Shells.SelectedInputs.ExpTail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Mix.Contenders

open Ages (Diagram)
open Graphical (Counts)
open Shells.Selected

universe v

section OneDiagram

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The sticky score from the launches counted. -/
lemma score_count (t : ℝ) (y : ℤ) (ω : S) : X.score 0 t 0 y ω =
    X.d * Cell.scoreFromZero X.N (Cell.marks ∘ X.B) .output 0 y (t / X.α).toNNReal ω -
      X.drift * t := by
  rw [score_site, zero_div]
  rfl

/-- Successive scores: m scores of the age t compare with one of the age m t. -/
lemma score_blocks (t : ℝ) (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    mgf (fun ω => X.score 0 t 0 0 ω - t * X.speed 0) X.law a ^ m ≤
      mgf (fun ω => X.score 0 (m * t) 0 0 ω - m * t * X.speed 0) X.law a := by
  have hd : 0 < X.d := X.d_pos
  have key (s : ℝ) : (fun ω => X.score 0 s 0 0 ω - s * X.speed 0) =
      fun ω => X.d * (flat X.N X.B (s / X.α) ω - (X.drift * s + s * X.speed 0) / X.d) := by
    funext ω
    rw [score_count, mul_sub, mul_div_cancel₀ _ hd.ne']
    unfold flat
    ring
  have h := flat_blocks X.clocks (t / X.α) ((X.drift * t + t * X.speed 0) / X.d) m
    (mul_nonneg hd.le ha)
  rw [key t, key (m * t), mgf_const_mul, mgf_const_mul]
  refine h.trans_eq ?_
  rw [mul_div_assoc (m:ℝ) t]
  congr 2
  funext ω
  congr 1
  ring

/-- The tails E:mix-10 as an exponential moment. -/
lemma flat_moment {c C t A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (h : ∀ z : ℝ, 0 < z → X.law.real {ω | z * A < |X.score 0 t 0 0 ω - t * X.speed 0|} ≤
      C * Real.exp (-(c * z))) :
    Integrable (fun ω => Real.exp (c/2 * |X.score 0 t 0 0 ω - t * X.speed 0| / A)) X.law ∧
      ∫ ω, Real.exp (c/2 * |X.score 0 t 0 0 ω - t * X.speed 0| / A) ∂X.law ≤
        max C 1 * Real.exp (c/2) / (1 - Real.exp (-(c/2))) := by
  have := X.prob
  have hm : AEMeasurable (fun ω => |X.score 0 t 0 0 ω - t * X.speed 0| / A) X.law :=
    (continuous_abs.measurable.comp_aemeasurable ((score_ae X t 0).sub_const _)).div_const _
  have h' := Shells.SelectedInputs.exp_of_tail hm hc fun z hz => by
    simpa only [lt_div_iff₀ hA] using h z (by linarith)
  simpa only [mul_div_assoc] using h'

end OneDiagram

/-- **L:mix-a53**, the deficit of the mean. -/
theorem mean_deficit (hS : UniformScale.{v}) (hR : UniformPowerRatio.{v})
    (hT : UniformDisplacement.{v}) (hD : UniformDeviation.{v}) :
    ∃ c K t₀ : ℝ, 0 < c ∧ 0 < K ∧ 1 ≤ t₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₀ ≤ t → IsScale X t A →
        c * A ≤ t * X.speed 0 - ∫ ω, X.score 0 t 0 0 ω ∂X.law ∧
        t * X.speed 0 - ∫ ω, X.score 0 t 0 0 ω ∂X.law ≤ K * A := by
  obtain ⟨_, _, s₁, _, _, hs₁, hS⟩ := hS
  obtain ⟨a, b, R, s₂, _, _, hb, hR1, hs₂, hR⟩ := hR
  obtain ⟨_, r, C, _, hr, _, hT⟩ := hT
  obtain ⟨c, _, s₃, hc, _, hs₃, hD⟩ := hD
  let τ := r/2
  let U := max C 1 * Real.exp (r/2) / (1 - Real.exp (-(r/2)))
  have hτ : 0 < τ := half_pos hr
  have hU : 0 < U := div_pos (mul_pos (lt_max_of_lt_right one_pos) (Real.exp_pos _))
    (sub_pos.2 ((Real.exp_lt_exp.2 (by linarith)).trans_eq Real.exp_zero))
  have hR0 : 0 < R := one_pos.trans_le hR1
  let u := τ/R
  have hu : 0 < u := div_pos hτ hR0
  have he : 0 < 1-b*2 := by linarith
  obtain ⟨m, hm, hl⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (((tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop (U/(c^2*u^2/64))))).exists
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := one_pos.trans_le hm1
  have hmb := Real.rpow_pos_of_pos hm0 b
  let θ := u/(m:ℝ)^b
  have hθ : 0 < θ := div_pos hu hmb
  have hUm : U ≤ m*(c^2*θ^2/64) := by
    change U/(c^2*u^2/64) ≤ (m:ℝ)^(1-b*2) at hl
    refine ((div_le_iff₀ (by positivity)).mp hl).trans_eq ?_
    rw [Real.rpow_sub hm0, Real.rpow_one, Real.rpow_mul hm0.le, Real.rpow_two]
    change _ = m*(c^2*(u/(m:ℝ)^b)^2/64)
    ring
  refine ⟨(c^2*θ^2/64)/((1+c*θ/8)*θ), U/τ, max s₁ (max s₂ s₃), by positivity, div_pos hU hτ,
    hs₁.trans (le_max_left _ _), fun S _ X t A ht hA => ?_⟩
  have := X.prob
  have ht1 : s₁ ≤ t := (le_max_left _ _).trans ht
  have ht2 : s₂ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have ht3 : s₃ ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have h1t : 1 ≤ t := hs₁.trans ht1
  have ht0 : 0 < t := one_pos.trans_le h1t
  have htm : t ≤ m*t := le_mul_of_one_le_left ht0.le hm1
  have hA0 : 0 < A := one_pos.trans_le hA.1
  obtain ⟨A', hA', -⟩ := (hS S X (m*t) (ht1.trans htm)).1
  have hA0' : 0 < A' := one_pos.trans_le hA'.1
  obtain ⟨hL, hf, -, -⟩ := hD S X t A ht3 hA
  have hi : Integrable (X.score 0 t 0 0) X.law := hL.integrable one_le_two
  have mom (s B : ℝ) (hs : 1 ≤ s) (hB : IsScale X s B) :=
    flat_moment X hr (one_pos.trans_le hB.1) fun z hz =>
      (((hT S X s B hs hB).2 s (by linarith) le_rfl).1 z hz).1
  obtain ⟨e1, e2⟩ := mom t A h1t hA
  obtain ⟨e3, e4⟩ := mom (m*t) A' (h1t.trans htm) hA'
  have hslope : θ/A ≤ τ/A' := by
    have h := (hR S X t (m*t) A A' ht2 htm hA hA').2.1
    rw [mul_div_cancel_right₀ _ ht0.ne', div_le_iff₀ hA0] at h
    rw [div_le_div_iff₀ hA0 hA0']
    refine (mul_le_mul_of_nonneg_left h hθ.le).trans_eq ?_
    change τ/R/(m:ℝ)^b*(R*(m:ℝ)^b*A) = τ*A
    field_simp
  refine ⟨deficit_compare hi hA0 hc hθ hm hf ?_ ?_, deficit_upper hi hA0 hτ e1 e2⟩
  · have e (ω : S) : θ/A*(X.score 0 t 0 0 ω - t*X.speed 0) =
        θ/A*X.d*flat X.N X.B (t/X.α) ω - θ/A*(X.drift*t + t*X.speed 0) := by
      rw [score_count]
      unfold flat
      ring
    simp only [e, Real.exp_sub]
    exact (Cell.score_exp_int (Cell.cell_inputs X.clocks) .output 0 0 _ _).div_const _
  · exact (score_blocks X t m (div_pos hθ hA0).le).trans
      ((deficit_major (div_pos hθ hA0).le hslope e3 e4).trans hUm)

end TetrominoDeposition.Mix.Contenders
