/-
Le Chen. B4, the mean increment over a uniform real age. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputsTarget
public import TetrominoDeposition.Cell.ExpectedScore
public import TetrominoDeposition.Cell.LegBound
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs

open Graphical

variable {μ : Measure Mark} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Marks}
  {v : ℝ}

lemma age_int (hc : Inputs μ P N B) (s : ℝ) (z : ℤ) :
    Integrable (chordScore μ N B s 0 z) P :=
  (Cell.lineScore_mean hc z (Cell.initialWindow (chordTime μ s)) .output 0).1

lemma age_mono (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (z : ℤ)
    {s t : ℝ} (hst : s ≤ t) :
    chordScore μ N B s 0 z ≤ᵐ[P] chordScore μ N B t 0 z := by
  have h : chordTime μ s ≤ chordTime μ t :=
    Real.toNNReal_mono (div_le_div_of_nonneg_right hst hμ.le)
  filter_upwards [Cell.search_event hc.1] with ω hω
  exact Cell.score_time_mono hω.1 hω.2 (B ω) .output z 0 h

lemma age_mean_mono (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (b : ℝ) (z : ℤ) :
    Monotone fun u => ∫ ω, chordScore μ N B (u+b) 0 z ω ∂P :=
  fun _ _ h => integral_mono_ae (age_int hc _ _) (age_int hc _ _)
    (age_mono hμ hc z (add_le_add_left h b))

/-- After translating the interval by r, only its ends remain. -/
lemma age_ends {F : ℝ → ℝ} (hF : Monotone F) (hn : ∀ u, 0 ≤ F u)
    {r H : ℝ} (hr : 0 ≤ r) (hH : 0 ≤ H) :
    IntegrableOn (fun u => F (u+r) - F u) (Icc 0 H) volume ∧
    (∫ u in Icc 0 H, F (u+r) - F u) ≤ r * F (H+r) := by
  have hi (a b : ℝ) : IntervalIntegrable F volume a b := hF.intervalIntegrable
  have hs : Monotone fun u => F (u+r) := fun _ _ h => hF (add_le_add_left h _)
  have ht : IntervalIntegrable (fun u => F (u+r)) volume 0 H := hs.intervalIntegrable
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hH).mp (ht.sub (hi 0 H)),?_⟩
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hH,
    intervalIntegral.integral_sub ht (hi 0 H),intervalIntegral.integral_comp_add_right F r,
    zero_add]
  have e₁ := intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r (H+r))
  have e₂ := intervalIntegral.integral_add_adjacent_intervals (hi 0 H) (hi H (H+r))
  have h₀ : 0 ≤ ∫ u in (0:ℝ)..r, F u :=
    intervalIntegral.integral_nonneg hr fun u _ => hn u
  have h₁ : ∫ u in H..(H+r), F u ≤ r * F (H+r) := by
    calc
      _ ≤ ∫ _ in H..(H+r), F (H+r) :=
        intervalIntegral.integral_mono_on (by linarith) (hi H (H+r)) intervalIntegrable_const
          fun _ hu => hF hu.2
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
  linarith only [e₁,e₂,h₀,h₁]

/-- Only the upper mean bound at the far end is needed for this direction. -/
theorem age_drift (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (hs : Sizes μ P N B v)
    (b r ε : ℝ) (hb : 0 ≤ b) (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      let F := fun u => ∫ ω, chordScore μ N B (u+b) 0 0 ω ∂P
      IntegrableOn (fun u => F (u+r) - F u) (Icc 0 H) volume ∧
      (∫ u in Icc 0 H, F (u+r) - F u) / H ≤ r*v + ε := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (r*((r+b)*v)/ε)] with H hH hE
  let F := fun u => ∫ ω, chordScore μ N B (u+b) 0 0 ω ∂P
  have hH₀ := zero_lt_one.trans_le hH
  have h₁ : 1 ≤ H+r+b := by linarith
  have hu : F (H+r) ≤ (H+r+b)*v :=
    sub_nonneg.mp ((hs _ h₁).2 _ ⟨h₁,le_rfl⟩).2.2.2.2.2.1
  have hn (u : ℝ) : 0 ≤ F u :=
    (Cell.lineScore_mean hc 0 (Cell.initialWindow (chordTime μ (u+b))) .output 0).2.1
  obtain ⟨hi,hm⟩ := age_ends (age_mean_mono hμ hc b 0) hn hr.le hH₀.le
  refine ⟨hi,(div_le_iff₀ hH₀).mpr (hm.trans ?_)⟩
  linarith only [mul_le_mul_of_nonneg_left hu hr.le,(div_le_iff₀ he).mp hE]

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
