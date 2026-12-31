/-
Le Chen. T:mix-order, statement only: the order of the variance, the speed and
the deviations on the line, uniform in the sticky fraction. Book, Chapter 1, with Chapters 4
and 14.
-/
module

public import TetrominoDeposition.Statement
public import Mathlib.Probability.BrownianMotion.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

universe u

/-! ### Heights from a line in physical time -/

/-- The single-cell update for real heights, without a floor. -/
def realUpdate (sticky : Bool) (left here right : ℝ) : ℝ :=
  if sticky then max (here + 1) (max left right) else here + 1

/-- A trajectory from the line i ↦ z i. It is constant between rings of its own
clock, and at a ring it reads the three heights just before that ring. -/
def LinePath (n : ℤ → ℝ≥0 → ℕ) (b : ℤ × ℕ → Bool) (z : ℝ) (h : ℤ → ℝ≥0 → ℝ) : Prop :=
  ∀ i, h i 0 = z * i ∧ IsCadlag (h i) ∧
    (∀ s t, s ≤ t → n i s = n i t → h i s = h i t) ∧
    ∀ t, 0 < t → leftLim (n i) t < n i t →
      h i t = realUpdate (b (i, leftLim (n i) t))
        (leftLim (h (i - 1)) t) (leftLim (h i) t) (leftLim (h (i + 1)) t)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- H is a version of the heights H_t^z on the given clocks and marks. -/
def LineHeights (P : Measure Ω) (N : Ω → ℤ → ℝ≥0 → ℕ) (B : Ω → ℤ × ℕ → Bool) (z : ℝ)
    (H : Ω → ℤ → ℝ≥0 → ℝ) : Prop :=
  (∀ i t, Measurable fun ω => H ω i t) ∧ ∀ᵐ ω ∂P, LinePath (N ω) (B ω) z (H ω)

/-! ### The Brownian model on the sticky clock at fraction zero -/

/-- Rate-one clocks and standard Brownian motions, one of each per site, all independent. -/
def BrownianClocks (P : Measure Ω) (N : Ω → ℤ → ℝ≥0 → ℕ) (W : Ω → ℤ → ℝ≥0 → ℝ) : Prop :=
  RateOne P N ∧ Measurable W ∧ IndepFun N W P ∧ iIndepFun (fun i ω => W ω i) P ∧
    ∀ i, IsBrownianReal (fun t ω => W ω i t) P

/-- A trajectory from the line i ↦ u i. Between rings of its own clock a site follows its
Brownian increments. At a ring it takes the largest of the three heights just before. -/
def BrownianPath (n : ℤ → ℝ≥0 → ℕ) (w : ℤ → ℝ≥0 → ℝ) (u : ℝ) (h : ℤ → ℝ≥0 → ℝ) : Prop :=
  ∀ i, h i 0 = u * i ∧ IsCadlag (h i) ∧
    (∀ s t, s ≤ t → n i s = n i t → h i t - h i s = w i t - w i s) ∧
    ∀ t, 0 < t → leftLim (n i) t < n i t →
      h i t = max (leftLim (h i) t) (max (leftLim (h (i - 1)) t) (leftLim (h (i + 1)) t))

/-- H is a version of the heights of the Brownian model from slope u. -/
def BrownianHeights (P : Measure Ω) (N : Ω → ℤ → ℝ≥0 → ℕ) (W : Ω → ℤ → ℝ≥0 → ℝ) (u : ℝ)
    (H : Ω → ℤ → ℝ≥0 → ℝ) : Prop :=
  (∀ i t, Measurable fun ω => H ω i t) ∧ ∀ᵐ ω ∂P, BrownianPath (N ω) (W ω) u (H ω)

/-- Realizability of the Brownian model, so that fraction zero is not empty. -/
def BrownianInputsExist : Prop :=
  ∃ (S : Type u) (_ : MeasurableSpace S) (P : Measure S), IsProbabilityMeasure P ∧
    ∃ (N : S → ℤ → ℝ≥0 → ℕ) (W : S → ℤ → ℝ≥0 → ℝ), BrownianClocks P N W

/-! ### The score on the sticky clock -/

/-- G ω s is G_s(u,0) at fraction α. For α > 0 it is d H_{s/α}^{u/d}(0) - d(1-α)s/α with
d = √α. For α = 0 it is the height at zero of the Brownian model. -/
def IsScore (α : unitInterval) (u : ℝ) (P : Measure Ω) (G : Ω → ℝ≥0 → ℝ) : Prop :=
  (0 < (α : ℝ) ∧ ∃ N B H, MarkedClocks α P N B ∧ LineHeights P N B (u / √(α : ℝ)) H ∧
    ∀ ω s, G ω s = √(α : ℝ) * H ω 0 (s / unitInterval.toNNReal α) -
      √(α : ℝ) * (1 - α) * s / α) ∨
  ((α : ℝ) = 0 ∧ ∃ N W H, BrownianClocks P N W ∧ BrownianHeights P N W u H ∧
    ∀ ω s, G ω s = H ω 0 s)

/-- Every choice of the clocks carries the heights named in the theorem. One full event
gives uniqueness among all deterministic trajectories. -/
def ModelsExist (α : unitInterval) : Prop :=
  InputsExist.{u} α ∧ BrownianInputsExist.{u} ∧
  (∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B →
    (∃ H, FlatSolution P N B H) ∧
    ∀ z : ℝ, ∃ H, LineHeights P N B z H ∧
      ∀ᵐ ω ∂P, ∀ h, LinePath (N ω) (B ω) z h → h = H ω) ∧
  ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → ℤ → ℝ≥0 → ℕ) (W : S → ℤ → ℝ≥0 → ℝ), BrownianClocks P N W →
    ∀ v : ℝ, ∃ H, BrownianHeights P N W v H ∧
      ∀ᵐ ω ∂P, ∀ h, BrownianPath (N ω) (W ω) v h → h = H ω

/-! ### The two speeds -/

/-- g u is the limit of the mean score per unit of sticky time, at every real slope u and
for every realization. The means are those of integrable variables. -/
def ScoreSpeed (α : unitInterval) (g : ℝ → ℝ) : Prop :=
  ∀ (v : ℝ) (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (G : S → ℝ≥0 → ℝ), IsScore α v P G →
    (∀ s, Integrable (fun ω => G ω s) P) ∧
    Tendsto (fun s : ℝ≥0 => (∫ ω, G ω s ∂P) / (s : ℝ)) atTop (𝓝 (g v))

/-- v z is the limiting speed in physical time from the line of physical slope z. -/
def PhysicalSpeed (α : unitInterval) (v : ℝ → ℝ) : Prop :=
  ∀ (z : ℝ) (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B →
    ∀ H, LineHeights P N B z H →
      (∀ t, Integrable (fun ω => H ω 0 t) P) ∧
      Tendsto (fun t : ℝ≥0 => (∫ ω, H ω 0 t ∂P) / (t : ℝ)) atTop (𝓝 (v z))

/-- A property of the flat score G_s(0,0) for every realization at fraction α. -/
def FlatScores (α : unitInterval)
    (Q : ∀ {S : Type u} [MeasurableSpace S], Measure S → (S → ℝ≥0 → ℝ) → Prop) : Prop :=
  ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (G : S → ℝ≥0 → ℝ), IsScore α 0 P G → Q P G

/-! ### The seven clauses. The constants are given and every fraction follows -/

/-- Clause 1, first line of E:mix-conclusion-U: V_α(t) for all t ≥ 0 from the zero profile. -/
def Clause1 (c C : ℝ) : Prop :=
  ∀ (α : unitInterval) (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B →
    ∀ H, FlatSolution P N B H → ∀ t : ℝ≥0,
      let X := fun ω => (H ω 0 t : ℝ)
      let r := (t : ℝ) * (1 + (α : ℝ) * t) ^ (-(1 / 3) : ℝ)
      MemLp X 2 P ∧ c * r ≤ variance X P ∧ variance X P ≤ C * r

/-- Clause 2, second line of E:mix-conclusion-U: Σ_α(s) for all s ≥ 0. -/
def Clause2 (c C : ℝ) : Prop :=
  ∀ α : unitInterval, FlatScores.{u} α fun P G => ∀ s : ℝ≥0,
    let X := fun ω => G ω s
    let r := (s : ℝ) * (1 + (s : ℝ)) ^ (-(1 / 3) : ℝ)
    MemLp X 2 P ∧ c * r ≤ variance X P ∧ variance X P ≤ C * r

/-- Clause 3, third line of E:mix-conclusion-U: the limit g exists and K = g - g 0 is quadratic
on the common interval of slopes. -/
def Clause3 (c C h₀ : ℝ) : Prop :=
  ∀ α : unitInterval, ∃ g : ℝ → ℝ, ScoreSpeed.{u} α g ∧
    ∀ v : ℝ, |v| ≤ h₀ → c * v ^ 2 ≤ g v - g 0 ∧ g v - g 0 ≤ C * v ^ 2

/-- Clause 4: the gain in physical limiting speed at slope z over the flat speed, α > 0. -/
def Clause4 (c C h₀ : ℝ) : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∃ v : ℝ → ℝ, PhysicalSpeed.{u} α v ∧
    ∀ z : ℝ, |√(α : ℝ) * z| ≤ h₀ →
      c * (α : ℝ) ^ (3 / 2 : ℝ) * z ^ 2 ≤ v z - v 0 ∧
      v z - v 0 ≤ C * (α : ℝ) ^ (3 / 2 : ℝ) * z ^ 2

/-- Clause 5: the deficit of the mean and the mean absolute deviation, from the common age on. -/
def Clause5 (c C s₀ : ℝ) : Prop :=
  ∀ α : unitInterval, ∃ g : ℝ → ℝ, ScoreSpeed.{u} α g ∧ FlatScores.{u} α fun P G =>
    ∀ s : ℝ≥0, s₀ ≤ s →
      let m := ∫ ω, G ω s ∂P
      let r := (s : ℝ) ^ (1 / 3 : ℝ)
      (c * r ≤ s * g 0 - m ∧ s * g 0 - m ≤ C * r) ∧
      c * r ≤ ∫ ω, |G ω s - m| ∂P ∧ ∫ ω, |G ω s - m| ∂P ≤ C * r

/-- Clause 6: the tail of the score about s g(0), at every threshold a > 0. -/
def Clause6 (c C s₀ : ℝ) : Prop :=
  ∀ α : unitInterval, ∃ g : ℝ → ℝ, ScoreSpeed.{u} α g ∧ FlatScores.{u} α fun P G =>
    ∀ s : ℝ≥0, s₀ ≤ s → ∀ a : ℝ, 0 < a →
      P.real {ω | a * (s : ℝ) ^ (1 / 3 : ℝ) < |G ω s - s * g 0|} ≤ C * Real.exp (-c * a)

/-- Clause 7: the L^q norms about the mean and about s g(0). The constants are chosen after the
order q and before the fraction. -/
def Clause7 (s₀ : ℝ) : Prop :=
  ∀ q : ℝ, 1 ≤ q → ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
    ∀ α : unitInterval, ∃ g : ℝ → ℝ, ScoreSpeed.{u} α g ∧ FlatScores.{u} α fun P G =>
      ∀ s : ℝ≥0, s₀ ≤ s → ∀ x : ℝ, x = ∫ ω, G ω s ∂P ∨ x = s * g 0 →
        let Y := fun ω => G ω s - x
        let r := (s : ℝ) ^ (1 / 3 : ℝ)
        MemLp Y (ENNReal.ofReal q) P ∧
        lo * r ≤ (eLpNorm Y (ENNReal.ofReal q) P).toReal ∧
        (eLpNorm Y (ENNReal.ofReal q) P).toReal ≤ hi * r

/-- **T:mix-order, statement only.** The models exist at every fraction, and one choice of c, C,
s₀, h₀, made before the fraction, serves all seven clauses. -/
def MixOrderTarget : Prop :=
  (∀ α : unitInterval, ModelsExist.{u} α) ∧
  ∃ c C s₀ h₀ : ℝ, 0 < c ∧ c < C ∧ 1 ≤ s₀ ∧ 0 < h₀ ∧
    Clause1.{u} c C ∧ Clause2.{u} c C ∧ Clause3.{u} c C h₀ ∧ Clause4.{u} c C h₀ ∧
    Clause5.{u} c C s₀ ∧ Clause6.{u} c C s₀ ∧ Clause7.{u} s₀

end TetrominoDeposition.Mix
