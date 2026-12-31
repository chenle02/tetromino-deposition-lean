/-
Le Chen. For T:uniform-lower: the bound for two sites, first at every positive fraction and
then, by the limit in the fraction at a fixed duration and distance, for the Brownian process.
Book, Chapter 15.
-/
module

public import TetrominoDeposition.Mix.UniformLowerTarget
public import TetrominoDeposition.Mix.UniformLower.Moments
import TetrominoDeposition.Mix.FractionZero
import TetrominoDeposition.Mix.FullOrder.Deficit
import TetrominoDeposition.Mix.Frac.Speed
import TetrominoDeposition.Mix.SpeedBridge
import TetrominoDeposition.Cell.CellTiltClosure
import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.UniformLowerProof

open Graphical Cell
open Ages (Diagram)

universe u

/-- A score field at one slope, read at the site 0, is a score. -/
lemma score_of_field {S : Type*} [MeasurableSpace S] {α : unitInterval} {P : Measure S}
    {G : S → ℝ → ℤ → ℝ≥0 → ℝ} (h : IsScoreField α P G) (v : ℝ) :
    IsScore α v P fun ω s => G ω v 0 s := by
  rcases h with ⟨ha, N, B, H, hm, hH, e⟩ | ⟨ha, N, W, H, hb, hH, e⟩
  · exact .inl ⟨ha, N, B, H v, hm, hH v, fun ω s => by simp [e]⟩
  · exact .inr ⟨ha, N, W, H v, hb, hH v, fun ω s => by simp [e]⟩

/-- `SpeedBridge.line_score` at every output site. -/
lemma site_score {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} (h : MarkedClocks α P N B) {z : ℝ}
    {H : Ω → ℤ → Time → ℝ} (hH : LineHeights P N B z H) :
    ∀ᵐ ω ∂P, ∀ y t, H ω y t - z * y = scoreFromZero N (marks ∘ B) .output z y t ω := by
  obtain ⟨U, -, use⟩ := cellTilt.{0}.1
  filter_upwards [hH.2, (depth_and_good (N := N) (P := P) h.1).2] with ω hp hω
  intro y t
  obtain ⟨ev, tilt⟩ := use _ hω (marks (B ω))
  have e := (ev.1 0 _).2 _ ((SpeedBridge.line_solution hω.1 z _).mp hp)
  have e0 : H ω y t = U (N ω) (marks (B ω)) 0 (fun x => z * (x : ℝ)) t y :=
    congrFun (congrFun e t) y
  rw [e0]
  exact tilt t y z

/-- At a positive fraction the flat scores of a field are those of a diagram, at all sites. -/
lemma field_at {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [hP : IsProbabilityMeasure P]
    {α : unitInterval} (hα : 0 < (α : ℝ)) {G : Ω → ℝ → ℤ → ℝ≥0 → ℝ} (hG : IsScoreField α P G) :
    ∃ X : Diagram Ω, X.law = P ∧
      ∀ᵐ ω ∂P, ∀ (s : ℝ≥0) (y : ℤ), G ω 0 y s = X.score 0 s 0 y ω := by
  obtain ⟨-, N, B, H, hm, hH, he⟩ | ⟨h0, -⟩ := hG
  swap
  · exact absurd h0 hα.ne'
  refine ⟨⟨α, hα, P, hP, N, B, hm⟩, rfl, ?_⟩
  filter_upwards [site_score hm (hH 0)] with ω hω s y
  have ht : s / unitInterval.toNNReal α = ((s : ℝ) / (α : ℝ)).toNNReal := by
    rw [Real.toNNReal_div s.coe_nonneg, Real.toNNReal_coe]
    congr 1
    exact NNReal.eq (Real.coe_toNNReal _ hα.le).symm
  have hw : moveWindow (((0 : ℝ) / (α : ℝ)).toNNReal)
      (initialWindow (((s : ℝ) / (α : ℝ)).toNNReal)) =
        initialWindow (((s : ℝ) / (α : ℝ)).toNNReal) := by
    apply Subtype.ext
    simp [moveWindow, initialWindow]
  rw [zero_div] at hw
  have k := hω y (s / unitInterval.toNNReal α)
  rw [zero_div, zero_mul, sub_zero] at k
  rw [he, k, ht]
  simp only [Diagram.score, Diagram.d, Diagram.drift, Diagram.slab, Diagram.physical,
    scoreFromZero, comp_apply, hw, zero_div]
  ring

/-- The bound for two sites with a constant a in the range and a constant h in the bound. -/
def SpaceAt (α : unitInterval) (a h : ℝ) : Prop :=
  ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (G : S → ℝ → ℤ → ℝ≥0 → ℝ), IsScoreField α P G → ∀ s : ℝ≥0, 2 ≤ (s : ℝ) →
      ∀ r : ℤ, 2 ≤ r → (r : ℝ) * (1 + scoreSpread P G s) ^ 2 ≤ a * s →
        h * √(r : ℝ) ≤ scoreStep P G s r

theorem space_positive : ∃ a h : ℝ, 0 < a ∧ 0 < h ∧
    ∀ α : unitInterval, 0 < (α : ℝ) → SpaceAt.{u} α a h := by
  obtain ⟨a, h, ha, hh, H⟩ := gap_first.{u}
  refine ⟨a, h, ha, hh, fun α hα S _ P _ G hG s hs r hr k => ?_⟩
  obtain ⟨X, hX, e⟩ := field_at hα hG
  lift r to ℕ using by omega
  have em : ∫ ω, G ω 0 0 s ∂P = X.mean s 0 := by
    rw [← hX] at e ⊢
    exact integral_congr_ae (e.mono fun ω h => h s 0)
  have e1 : scoreSpread P G s = X.fluct s 0 := by
    unfold scoreSpread
    rw [em]
    rw [← hX] at e ⊢
    exact integral_congr_ae (e.mono fun ω h => by simp only [h s 0])
  have e2 : scoreStep P G s r = ∫ ω, |priceGap X s r ω| ∂X.law := by
    unfold scoreStep
    rw [← hX] at e ⊢
    exact integral_congr_ae (e.mono fun ω h => by simp only [h s 0, h s r, priceGap])
  rw [e1] at k
  rw [e2]
  exact_mod_cast H S X s hs r (by omega) (by exact_mod_cast k)

/-- The same bound for the Brownian process, with half the constant in the range. -/
theorem space_zero {a h : ℝ} (ha : 0 < a)
    (H : ∀ α : unitInterval, 0 < (α : ℝ) → SpaceAt.{u} α a h) : SpaceAt.{u} 0 (a / 2) h := by
  intro S _ P _ G hG s hs r hr k
  have L := Frac.fractionLimits.{u}
  obtain ⟨α, S', _, P', _, G₁, hα, lim, h₁⟩ := FractionZero.scores_near.{u}
  choose K hK _ using fun n => FractionZero.score_field (h₁ n)
  have hK0 (n : ℕ) := score_of_field (hK n) 0
  have hG0 := score_of_field hG 0
  -- the mean deviations converge
  have l₁ := FractionZero.score_limit L lim hK0 hG0 s (F := fun x => x) continuous_id
    ⟨1, 1, fun x => by linarith⟩
  have l₂ := FractionZero.score_limit L lim hK0 hG0 s
    (F := fun x => |x - ∫ ω, G ω 0 0 s ∂P|) (by fun_prop) ⟨1 + |∫ ω, G ω 0 0 s ∂P|, 1, fun x => by
      rw [abs_abs, pow_one]
      nlinarith [abs_sub x (∫ ω, G ω 0 0 s ∂P), abs_nonneg x, abs_nonneg (∫ ω, G ω 0 0 s ∂P)]⟩
  have z : Tendsto (fun n => |(∫ ω, K n ω 0 0 s ∂P' n) - ∫ ω, G ω 0 0 s ∂P|) atTop (𝓝 0) := by
    simpa using (l₁.2.2.sub_const (∫ ω, G ω 0 0 s ∂P)).abs
  have d : Tendsto (fun n => scoreSpread (P' n) (K n) s) atTop (𝓝 (scoreSpread P G s)) := by
    have q := (squeeze_zero_norm (fun n => deviation_center (l₁.1 n) _ _) z).add l₂.2.2
    simpa [scoreSpread] using q
  -- the mean differences converge
  have j : Tendsto (fun n => scoreStep (P' n) (K n) s r) atTop (𝓝 (scoreStep P G s r)) := by
    have q := (L.1 α 0 lim S' P' K hK S P G hG 2 (fun _ => 0) ![0, r] s
      (fun x => |x 0 - x 1|) (by fun_prop) ⟨2, 1, fun x => ?_⟩).2.2
    · simpa [scoreStep] using q
    · rw [abs_abs, pow_one]
      have h0 := norm_le_pi_norm x 0
      have h1 := norm_le_pi_norm x 1
      rw [Real.norm_eq_abs] at h0 h1
      linarith [abs_sub (x 0) (x 1), norm_nonneg x]
  -- the distance r is admitted at small fractions
  have lt : (r : ℝ) * (1 + scoreSpread P G s) ^ 2 < a * s := by nlinarith
  have ev := (((d.const_add 1).pow 2).const_mul (r : ℝ)).eventually_le_const lt
  exact ge_of_tendsto j (ev.mono fun n hn => H (α n) (hα n) (S' n) (P' n) (K n) (hK n) s hs r hr hn)

end TetrominoDeposition.Mix.UniformLowerProof
