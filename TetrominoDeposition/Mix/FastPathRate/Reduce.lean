/-
Le Chen. L:mix-rate: the lemma from two facts about chances, both uniform in
the fraction. `RateScale` is the thin region and its extra launches at every large scale k;
`RateOne` is a bound on the rate at the gain one. The constants of the library's lemma on scales
depend on the function it is given, so it is applied once, to the supremum of all the rates.
-/
module

public import TetrominoDeposition.Mix.FastPathRate.Choice
public import TetrominoDeposition.Mix.FastPathRate.Lower
public import TetrominoDeposition.Mix.FastPathRate.RealGain
public import TetrominoDeposition.Cell.PowerRateScales

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Mix.FastPathRate

open Ages (Diagram)
open Cell.Rate (upper_of_scales PowerBounds)

universe v

/-- At every large k the rate at the gain k^(-1+τ/2)/8 is at most C/k. -/
def RateScale.{w} : Prop :=
  ∃ τ C : ℝ, 0 < τ ∧ τ < 1 ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 1 ≤ k →
    ∀ (S : Type w) [MeasurableSpace S] (X : Diagram S),
      stickyRate X (1 / 8 * (k : ℝ) ^ (-(1 - τ / 2))) ≤ C / k

/-- The rate at the gain one is bounded. -/
def RateOne.{w} : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (S : Type w) [MeasurableSpace S] (X : Diagram S), stickyRate X 1 ≤ C

section one

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

lemma rate_mono : Monotone (stickyRate X) := by
  rw [show stickyRate X = _ from funext (rate_eq X)]
  exact (gains X).rate_mono

lemma rate_nonneg (b : ℝ) : 0 ≤ stickyRate X b := by
  rw [rate_eq]
  exact (gains X).rate_nonneg b

end one

/-- The upper half of (E:mix-24), with constants before the fraction. -/
theorem rate_upper (h1 : RateOne.{v}) (h2 : RateScale.{v}) : ∃ σ C : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < C ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (b : ℝ), 0 < b → b ≤ 1 →
      stickyRate X b ≤ C * b ^ (1 + σ) := by
  obtain ⟨C₁, hC₁, one⟩ := h1
  obtain ⟨τ, C, hτ, hτ1, hC, k₀, scale⟩ := h2
  let E : ℝ → Set ℝ := fun b => {x | ∃ (S : Type v) (_ : MeasurableSpace S) (X : Diagram S),
    x = stickyRate X (min b 1)}
  let J : ℝ → ℝ := fun b => sSup (E b)
  have bdd (b : ℝ) : BddAbove (E b) := ⟨C₁, by
    rintro x ⟨S, _, X, rfl⟩
    exact (rate_mono X (min_le_right _ _)).trans (one S X)⟩
  have below (b : ℝ) (S : Type v) [MeasurableSpace S] (X : Diagram S) :
      stickyRate X (min b 1) ≤ J b := le_csSup (bdd b) ⟨S, _, X, rfl⟩
  have J0 (b : ℝ) : 0 ≤ J b := Real.sSup_nonneg (by
    rintro x ⟨S, _, X, rfl⟩
    exact rate_nonneg X _)
  have Jmono : MonotoneOn J (Ici 0) := fun b _ b' _ hb => Real.sSup_le (by
    rintro x ⟨S, _, X, rfl⟩
    exact (rate_mono X (min_le_min_right 1 hb)).trans (below b' S X)) (J0 b')
  obtain ⟨σ, K, hσ, hσ1, hK, up⟩ := upper_of_scales Jmono (θ := 1 - τ / 2) (a := 1 / 8) (C := C)
    (by linarith) (by linarith) (by norm_num) hC (k₀ := k₀) fun k hk hk1 => by
      have hkr : (0 : ℝ) < k := by exact_mod_cast hk1
      refine Real.sSup_le ?_ (by positivity)
      rintro x ⟨S, _, X, rfl⟩
      exact (rate_mono X (min_le_left _ _)).trans (scale k hk hk1 S X)
  refine ⟨σ, K, hσ, hσ1, hK, fun S _ X b hb hb1 => ?_⟩
  have h := below b S X
  rw [min_eq_left hb1] at h
  exact h.trans (up b hb hb1)

/-- **L:mix-rate from the two facts.** -/
theorem stickyRate_of (h1 : RateOne.{v}) (h2 : RateScale.{v}) : UniformStickyRate.{v} := by
  obtain ⟨a, ha, low⟩ := rate_lower.{v}
  obtain ⟨σ, C, hσ, hσ1, hC, up⟩ := rate_upper h1 h2
  obtain ⟨y₀, hy, hy1, choice⟩ := choice_uniform hσ ha hC
  refine ⟨σ, a, C, y₀, hσ, hσ1, ha, hC, hy, hy1, fun S _ X => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := rate_basics X
  have pb : PowerBounds (stickyRate X) σ a C := fun b hb hb1 => ⟨low S X b hb hb1, up S X b hb hb1⟩
  exact ⟨b1, b2, b3, b4, pb, choice _ pb⟩

end TetrominoDeposition.Mix.FastPathRate
