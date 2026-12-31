/-
Le Chen. Uniform cutoffs, both gaps and the physical inverse. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SpeedGaps.FlatMean
public import TetrominoDeposition.Ring.WeakSign.Closure
public import TetrominoDeposition.Ring.UpperLoss.Closure
public import TetrominoDeposition.Ring.ConditionalMatch.Closure

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring.SpeedGaps

open Graphical

/-- The finite comparison needed before passing to speed. The same g
and width cutoff serve all choices of the marked clocks and matching
time. The duration may depend on the match but is fixed before k. -/
def FiniteComparison.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (B : ℝ → ℝ) (t₀ a b R F c : ℝ), Box.firstRatios B t₀ a R →
      a < b → b < 1/2 → (∀ s t, t₀ ≤ s → s ≤ t → B t / B s ≤ R * (t/s)^b) →
      0 < F → 0 < c →
    ∀ (δ t₁ : ℝ) (p : ℝ → ℝ), 0 < δ → (∀ D, 1 ≤ D → 0 < p D) →
    ∀ C₁ p₁ C₃ p₃ : ℝ, 0 < C₁ → 0 < p₁ → 0 < C₃ → 0 < p₃ →
    ∃ (L₁ : ℕ) (g : ℝ), 0 < g ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M)
        Box.fullPenalty P N M (v 0) B t₀ F c → Box.lineShortfall P N M (v 0) B δ t₁ p →
        Box.fullJoin P N M (v 0) B 1 C₁ p₁ → Box.fullJoin P N M (v 0) B 3 C₃ p₃ →
        ∀ (L : ℕ) [NeZero L], L₁ ≤ L → ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L : ℝ) →
          ∃ d : Time, 0 < (d : ℝ) ∧ (d : ℝ) ≤ 3 * T ∧
            ∀ k : ℕ, 0 < k → ∃ m : ℕ → ℝ,
              m 0 = flatMean L P N M (k * d) ∧ m k = flatMean (2*L) P N M (k * d) ∧
              ∀ j, j < k → g * Real.sqrt L ≤ m (j+1) - m j

/-- Only the last specialization uses the physical inverse. -/
lemma of_finite_comparison.{u} (step : FiniteComparison.{u}) : SpeedGaps.{u} := by
  intro α hα
  obtain ⟨hex, upper⟩ := upperLoss.{u} α hα
  refine ⟨hex, ?_⟩
  intro B t₀ a b R F c hr hab hb hu hF hc δ t₁ p hδ hp C₁ p₁ C₃ p₃ h₁ hp₁ h₃ hp₃
  obtain ⟨K, _, hK⟩ := upper B t₀ a R F c hr hF hc C₁ p₁ h₁ hp₁
  obtain ⟨L₁, g, hg, hstep⟩ := step α hα B t₀ a b R F c hr hab hb hu hF hc
    δ t₁ p hδ hp C₁ p₁ C₃ p₃ h₁ hp₁ h₃ hp₃
  obtain ⟨_, _, τ, _, hτ⟩ := conditionalMatch B t₀ a R hr
  obtain ⟨L₂, h₂⟩ := exists_nat_gt ((B t₀)^2)
  refine ⟨max 6 (max L₁ L₂), g / 3, max (g / 3) K, le_max_left _ _,
    div_pos hg (by norm_num), le_max_left _ _, ?_⟩
  intro Ω _ P _ N M hm v hpen hlow hj₁ hj₃ μ L _ hL l small large
  have h₆ : 6 ≤ L := (le_max_left _ _).trans hL
  have hwidth : 3 ≤ L := by omega
  have hlo : max L₁ L₂ ≤ L := (le_max_right _ _).trans hL
  have hsize : (B t₀)^2 ≤ (L : ℝ) :=
    h₂.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hlo))
  obtain ⟨hτ₀, _, hτL, hτA, _, hv⟩ := hτ L hsize
  have sign : large ≤ v 0 := ((weakSign α hα).2 Ω P N M hm L hwidth).2
  have chain (T : ℝ) (ht : t₀ ≤ T) (he : (B T)^2 = l) :
      g / 3 * (Real.sqrt l / T) ≤ large - small ∧ large - small ≤ v 0 - small ∧
      v 0 - small ≤ max (g/3) K * (Real.sqrt l / T) := by
    obtain ⟨d, hd, hdt, h⟩ := hstep Ω P N M hm hpen hlow hj₁ hj₃ L
      ((le_max_left _ _).trans hlo) T ht he
    refine ⟨gap_of_blocks hm hwidth hg hd hdt h, sub_le_sub sign le_rfl, ?_⟩
    have hupper := hK Ω P N M hm hpen hj₁ L hwidth T ht he
    rw [mul_div_assoc] at hupper
    exact hupper.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (div_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (hr.1.trans ht))))
  refine ⟨⟨τ L, hτ₀, hτL⟩, chain, ?_⟩
  intro inv κ
  have eq : Real.sqrt l / τ L = κ := by
    change Real.sqrt (L : ℝ) / τ L = κ
    rw [← hτA]
    exact (hv v inv).2.1
  exact eq ▸ chain (τ L) hτ₀ hτL

end TetrominoDeposition.Ring.SpeedGaps
