/-
Le Chen. Passage of the sticky fraction to a limit, for one score and for the speed. Scores
exist at every fraction in [0,1], fractions α_n > 0 with limit 0 carry flat scores, and along
every convergent sequence of fractions the means of one flat score and the speeds converge.
The convergence is that of `FractionLimits` (unit E3), which is a hypothesis where it is used.
Book, Chapter 14, L:power-score. The bridge `score_field` is in Mix/ScoreField.lean.
-/
module

public import TetrominoDeposition.Mix.ScoreField
import TetrominoDeposition.Mix.SpeedBridge
import TetrominoDeposition.Mix.ZeroShape
import TetrominoDeposition.Mix.Frac.Exists
import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.FractionZero

universe u

/-- Scores exist at every fraction and every slope. -/
theorem score_exists (α : unitInterval) (v : ℝ) :
    ∃ (S : Type u) (_ : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
      (G : S → ℝ≥0 → ℝ), IsScore α v P G := by
  rcases (α.2.1 : (0 : ℝ) ≤ α).eq_or_lt with ha | ha
  · obtain ⟨S, m, P, hP, N, W, h⟩ := Frac.brownian_exists.{u}
    obtain ⟨H, hH⟩ := ZeroShape.heights_exist h v
    exact ⟨S, m, P, hP, fun ω s => H ω 0 s, .inr ⟨ha.symm, N, W, H, h, hH, fun _ _ => rfl⟩⟩
  · obtain ⟨S, m, P, hP, N, B, h⟩ := Cell.bits_exist.{u} α
    obtain ⟨H, hH, -⟩ := SpeedBridge.line_heights h (v / √(α : ℝ))
    exact ⟨S, m, P, hP, _, .inl ⟨ha, N, B, H, h, hH, fun _ _ => rfl⟩⟩

/-- Fractions α_n > 0 with limit 0, and a flat score at each of them. -/
theorem scores_near : ∃ (α : ℕ → unitInterval) (S : ℕ → Type u) (_ : ∀ n, MeasurableSpace (S n))
    (P : ∀ n, Measure (S n)) (_ : ∀ n, IsProbabilityMeasure (P n)) (G : ∀ n, S n → ℝ≥0 → ℝ),
    (∀ n, 0 < (α n : ℝ)) ∧ Tendsto α atTop (𝓝 0) ∧ ∀ n, IsScore (α n) 0 (P n) (G n) := by
  let α (n : ℕ) : unitInterval :=
    ⟨1 / ((n : ℝ) + 1), by positivity, div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
      (by positivity)⟩
  choose S m P hP G h using fun n => score_exists.{u} (α n) 0
  exact ⟨α, S, m, P, hP, G, fun n => Nat.one_div_pos_of_nat,
    tendsto_subtype_rng.2 tendsto_one_div_add_atTop_nhds_zero_nat, h⟩

/-- A score is measurable at each time. -/
theorem score_measurable {S : Type*} [MeasurableSpace S] {α : unitInterval} {v : ℝ}
    {P : Measure S} {G : S → ℝ≥0 → ℝ} (h : IsScore α v P G) (s : ℝ≥0) :
    Measurable fun ω => G ω s := by
  rcases h with ⟨-, N, B, H, -, hH, e⟩ | ⟨-, N, W, H, -, hH, e⟩
  · simp only [e]
    exact ((hH.1 0 _).const_mul _).sub_const _
  · simp only [e]
    exact hH.1 0 s

/-- The means of a continuous function of polynomial growth of one flat score converge. -/
theorem score_limit (L : FractionLimits.{u}) {α : ℕ → unitInterval} {β : unitInterval}
    (hα : Tendsto α atTop (𝓝 β)) {S : ℕ → Type u} [∀ n, MeasurableSpace (S n)]
    {P : ∀ n, Measure (S n)} [∀ n, IsProbabilityMeasure (P n)] {G : ∀ n, S n → ℝ≥0 → ℝ}
    (h : ∀ n, IsScore (α n) 0 (P n) (G n)) {S' : Type u} [MeasurableSpace S'] {Q : Measure S'}
    [IsProbabilityMeasure Q] {G' : S' → ℝ≥0 → ℝ} (h' : IsScore β 0 Q G') (s : ℝ≥0)
    {F : ℝ → ℝ} (cF : Continuous F) (gF : ∃ (C : ℝ) (p : ℕ), ∀ x, |F x| ≤ C * (1 + |x|) ^ p) :
    (∀ n, Integrable (fun ω => F (G n ω s)) (P n)) ∧ Integrable (fun ω => F (G' ω s)) Q ∧
      Tendsto (fun n => ∫ ω, F (G n ω s) ∂P n) atTop (𝓝 (∫ ω, F (G' ω s) ∂Q)) := by
  choose K hK e using fun n => score_field (h n)
  obtain ⟨K', hK', e'⟩ := score_field h'
  obtain ⟨C, p, b⟩ := gF
  have := L.1 α β hα S P K hK S' Q K' hK' 1 (fun _ => 0) (fun _ => 0) s (fun x => F (x 0))
    (by fun_prop) ⟨C, p, fun x => by simpa [Pi.norm_def] using b (x 0)⟩
  simpa only [e, e'] using this

/-- The speed at a fraction is unique. -/
theorem speed_unique {α : unitInterval} {g k : ℝ → ℝ} (hg : ScoreSpeed.{u} α g)
    (hk : ScoreSpeed.{u} α k) : g = k := by
  funext v
  obtain ⟨S, _, P, _, G, h⟩ := score_exists.{u} α v
  exact tendsto_nhds_unique (hg v S P G h).2 (hk v S P G h).2

/-- The speeds converge at every slope. -/
theorem speed_limit (L : FractionLimits.{u}) {α : ℕ → unitInterval} {β : unitInterval}
    (hα : Tendsto α atTop (𝓝 β)) {g : ℕ → ℝ → ℝ} {k : ℝ → ℝ}
    (hg : ∀ n, ScoreSpeed.{u} (α n) (g n)) (hk : ScoreSpeed.{u} β k) (v : ℝ) :
    Tendsto (fun n => g n v) atTop (𝓝 (k v)) := by
  obtain ⟨f, hf, cf⟩ := L.2
  rw [speed_unique hk (hf β)]
  simp only [fun n => speed_unique (hg n) (hf (α n))]
  exact (cf.tendsto (β, v)).comp (hα.prodMk_nhds tendsto_const_nhds)

end TetrominoDeposition.Mix.FractionZero
