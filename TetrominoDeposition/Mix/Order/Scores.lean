/-
Le Chen. First part of the proof: the scores and the speeds of
`OrderTarget` at a positive fraction are those of a diagram, and the physical speed is the
sticky speed rescaled. Book, Chapter 19, E:mix-1.
-/
module

public import TetrominoDeposition.Mix.OrderSupplyTarget
import TetrominoDeposition.Mix.SpeedBridge
import TetrominoDeposition.Mix.ZeroScore
import TetrominoDeposition.Mix.ScoreBias

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.Order

open Graphical Cell
open Ages (Diagram)

universe u

variable {α : unitInterval}

/-- Every score at α > 0 is `X.score 0 s v 0` for a diagram on the same space, at all ages on one
full event. -/
theorem score_at {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [hP : IsProbabilityMeasure P]
    (hα : 0 < (α : ℝ)) {v : ℝ} {G : Ω → ℝ≥0 → ℝ} (hG : IsScore α v P G) :
    ∃ X : Diagram Ω, X.α = α ∧ X.law = P ∧ ∀ᵐ ω ∂P, ∀ s : ℝ≥0, G ω s = X.score 0 s v 0 ω := by
  obtain ⟨-, N, B, H, hm, hH, he⟩ | ⟨h0, -⟩ := hG
  swap
  · exact absurd h0 hα.ne'
  refine ⟨⟨α, hα, P, hP, N, B, hm⟩, rfl, rfl, ?_⟩
  filter_upwards [SpeedBridge.line_score hm hH] with ω hω s
  have ht : s / unitInterval.toNNReal α = ((s : ℝ) / (α : ℝ)).toNNReal := by
    rw [Real.toNNReal_div s.coe_nonneg, Real.toNNReal_coe]
    congr 1
    exact NNReal.eq (Real.coe_toNNReal _ hα.le).symm
  have hw : moveWindow (((0 : ℝ) / (α : ℝ)).toNNReal)
      (initialWindow (((s : ℝ) / (α : ℝ)).toNNReal)) =
        initialWindow (((s : ℝ) / (α : ℝ)).toNNReal) := by
    apply Subtype.ext
    simp [moveWindow, initialWindow]
  rw [he, hω, ht]
  simp only [Diagram.score, Diagram.d, Diagram.drift, Diagram.slab, Diagram.physical,
    scoreFromZero, comp_apply, hw]
  ring

/-- The score is integrable at every age and slope. -/
lemma score_int {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω) (v : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (X.score 0 s v 0) X.law := by
  obtain ⟨C, -, use⟩ := uniformScore |v| (abs_nonneg v)
  obtain ⟨-, e, -⟩ := (use Ω X).2.1 v le_rfl
  have hD : 0 < stickyGain |v| := by unfold stickyGain; positivity
  let θ := 1 / (2 * stickyGain |v|)
  have hθ : 0 < θ := by positivity
  have p := (e s θ hs (abs_of_pos hθ).le 0).1
  have m := (e s (-θ) hs (by rw [abs_neg]; exact (abs_of_pos hθ).le) 0).1
  have i := integrable_pow_of_integrable_exp_mul (t := θ)
    (X := fun ω => X.score 0 s v 0 ω - X.mean s v) hθ.ne' p m 1
  simp only [pow_one] at i
  refine (i.add (integrable_const (X.mean s v))).congr (.of_forall fun ω => ?_)
  simp only [Pi.add_apply, sub_add_cancel]

/-- One speed at each positive fraction: it is that of every diagram, on every space. -/
theorem speed_at (hα : 0 < (α : ℝ)) : ∃ g : ℝ → ℝ, ScoreSpeed.{u} α g ∧
    ∀ (S : Type u) [MeasurableSpace S] (X : Diagram S), X.α = α → X.speed = g := by
  obtain ⟨f, hf, -⟩ := ZeroScore.speed_family
  have sp (S : Type u) [MeasurableSpace S] (X : Diagram S) (h : X.α = α) : X.speed = f α := by
    subst h
    exact ZeroScore.speed_unique (ZeroScore.speed_diagram X) (hf X.α)
  refine ⟨f α, fun v S _ P _ G hG => ?_, sp⟩
  obtain ⟨X, hX, rfl, e⟩ := score_at hα hG
  have at_age (s : ℝ≥0) : (fun ω => G ω s) =ᵐ[X.law] X.score 0 s v 0 := by
    filter_upwards [e] with ω h using h s
  refine ⟨fun s => (score_int X v s.2).congr (at_age s).symm, ?_⟩
  obtain ⟨C, -, use⟩ := uniformScore |v| (abs_nonneg v)
  have lim := (((use S X).2.1 v le_rfl).2.2.1).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  rw [sp S X hX] at lim
  refine lim.congr fun s => ?_
  change X.mean s v / s = _
  rw [integral_congr_ae (at_age s)]
  rfl

/-- **The physical speed**, E:mix-1. A height from the line of slope z is a score at the slope √α z,
so v(z) = √α g(√α z) + (1-α). -/
theorem physical_speed (hα : 0 < (α : ℝ)) {g : ℝ → ℝ} (hg : ScoreSpeed.{u} α g) :
    PhysicalSpeed.{u} α fun z => √(α : ℝ) * g (√(α : ℝ) * z) + (1 - α) := by
  intro z S _ P _ N B hm H hH
  have hd : 0 < √(α : ℝ) := Real.sqrt_pos.2 hα
  have hsq : √(α : ℝ) * √(α : ℝ) = α := Real.mul_self_sqrt hα.le
  let e := unitInterval.toNNReal α
  have he : (e : ℝ) = α := rfl
  have he0 : 0 < e := NNReal.coe_pos.1 hα
  obtain ⟨hi, hl⟩ := hg (√(α : ℝ) * z) S P
    (fun ω s => √(α : ℝ) * H ω 0 (s / e) - √(α : ℝ) * (1 - α) * s / α)
    (.inl ⟨hα, N, B, H, hm, by rwa [mul_div_cancel_left₀ _ hd.ne'], fun _ _ => rfl⟩)
  have hc (t : ℝ≥0) : e * t / e = t := mul_div_cancel_left₀ t he0.ne'
  have hI (t : ℝ≥0) : Integrable (fun ω => √(α : ℝ) * H ω 0 t) P := by
    have := (hi (e * t)).add (integrable_const (√(α : ℝ) * (1 - α) * (e * t : ℝ≥0) / α))
    refine this.congr (.of_forall fun ω => ?_)
    simp only [Pi.add_apply, hc, sub_add_cancel]
  have hJ (t : ℝ≥0) : Integrable (fun ω => H ω 0 t) P :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.2 hd.ne') _).1 (hI t)
  refine ⟨hJ, ?_⟩
  have ht : Tendsto (fun t : ℝ≥0 => e * t) atTop atTop := tendsto_id.const_mul_atTop he0
  refine (((hl.comp ht).const_mul √(α : ℝ)).add_const (1 - (α : ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t h0
  have h0' : (0 : ℝ) < t := NNReal.coe_pos.2 h0
  simp only [comp_apply, hc]
  rw [integral_sub (hI t) (integrable_const _), integral_const_mul, integral_const, probReal_univ,
    one_smul, NNReal.coe_mul, he]
  generalize (∫ ω, H ω 0 t ∂P) = I
  field_simp
  rw [Real.sq_sqrt hα.le]
  ring

/-- Clause 4 at a fraction follows from Clause 3 there, with the same constants. -/
theorem gain_physical (hα : 0 < (α : ℝ)) {c C h : ℝ} (k : SpeedGainAt.{u} α c C h) :
    ∃ v : ℝ → ℝ, PhysicalSpeed.{u} α v ∧ ∀ z : ℝ, |√(α : ℝ) * z| ≤ h →
      c * (α : ℝ) ^ (3 / 2 : ℝ) * z ^ 2 ≤ v z - v 0 ∧
      v z - v 0 ≤ C * (α : ℝ) ^ (3 / 2 : ℝ) * z ^ 2 := by
  obtain ⟨g, hg, k⟩ := k
  refine ⟨_, physical_speed hα hg, fun z hz => ?_⟩
  have hsq : √(α : ℝ) ^ 2 = α := Real.sq_sqrt hα.le
  have e : (α : ℝ) ^ (3 / 2 : ℝ) = √(α : ℝ) * √(α : ℝ) ^ 2 := by
    rw [hsq, Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hα,
      Real.rpow_one]
  obtain ⟨a, b⟩ := k _ hz
  have a := mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg (α : ℝ))
  have b := mul_le_mul_of_nonneg_left b (Real.sqrt_nonneg (α : ℝ))
  rw [mul_zero, e]
  constructor <;> [refine le_trans (le_of_eq ?_) (a.trans_eq ?_);
    refine (le_of_eq ?_).trans (b.trans_eq ?_)] <;> ring

end TetrominoDeposition.Mix.Order
