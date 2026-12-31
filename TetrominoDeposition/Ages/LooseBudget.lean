/-
Le Chen. The shortfall and rise when the budget dominates the duration. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.WideRiseSites
public import TetrominoDeposition.Ages.TailMomentRise
public import TetrominoDeposition.Ages.TailMomentShortfall
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages.Diagram

universe v

/-- The number of sites is linear in D and the moment per site linear in r. -/
lemma loose_rise {A E r D w : ℝ} (hA : 0 ≤ A) (hr : 1 ≤ r) (hrD : r ≤ D)
    (hw : 0 ≤ w) (hs : w ≤ A*(r+D)) (hD : 64*(4*A+3)*E^2*r ≤ D) :
    Real.sqrt ((2*(⌈w⌉₊:ℝ)+1)*(E*(1+Real.sqrt r))^2) ≤ D/4 := by
  have hr' := zero_le_one.trans hr
  have hD' := hr'.trans hrD
  have hx : 2*(⌈w⌉₊:ℝ)+1 ≤ (4*A+3)*D := by
    linarith only [Nat.ceil_lt_add_one hw,hs,mul_le_mul_of_nonneg_left hrD hA,hr,hrD]
  have hy : (E*(1+Real.sqrt r))^2 ≤ E^2*(4*r) := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg E)
    linarith only [sq_nonneg (Real.sqrt r-1),Real.sq_sqrt hr',hr]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine (mul_le_mul hx hy (sq_nonneg _) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hD hD']

/-- Choose one ratio for the shortfall and the second norm of the rise.
Each receives a quarter of the budget. -/
lemma loose_budget {a c C cap : ℝ} (ha : 0 < a) (hc : 0 < c) (hC : 0 < C)
    (hcap : 0 < cap) (M : ℝ) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u r D w γ : ℝ},
      LineInput.{v} → X.KernelInput → X.ScoreBounds a c C → X.SpeedInput a γ M →
      |u| ≤ a → 1 ≤ r → Q*r ≤ D → 0 ≤ w → w ≤ (1+1/cap)*(r+D) →
      (∫ ω, X.shortfall u r ω ∂X.law) + Real.sqrt (∫ ω, (X.rise u r w ω)^2 ∂X.law) ≤ D/2 := by
  let A := 1+1/cap
  let S := shortfallConstant a c C M
  let E := tailMomentConstant c 2
  let Q := max 1 (max (8*S) (64*(4*A+3)*E^2))
  have hQ : 1 ≤ Q := le_max_left _ _
  refine ⟨Q,hQ,?_⟩
  intro Ω _ X u r D w γ h hk hb hv hu hr hD hw hs
  have hr' := zero_lt_one.trans_le hr
  have hrD := (le_mul_of_one_le_left hr'.le hQ).trans hD
  have hS : 8*S*r ≤ D :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hr'.le).trans hD
  have hE : 64*(4*A+3)*E^2*r ≤ D :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hr'.le).trans hD
  have h₁ : (∫ ω, X.shortfall u r ω ∂X.law) ≤ D/4 := by
    refine (shortfall_moment hk hb hv hc hC hu hr'.le).2.trans ?_
    have hpos : 0 < S := shortfallConstant_pos ha.le hC c M
    change S*(1+r) ≤ D/4
    linarith only [hS,le_mul_of_one_le_right hpos.le hr]
  obtain ⟨hi,he⟩ := score_rise_square_zero hb hc
    (hu.trans (le_add_of_nonneg_right zero_le_one)) hr'
  have h₂ := (Real.sqrt_le_sqrt (rise_sq_single h hw hi he).2).trans
    (loose_rise (by positivity) hr hrD hw hs hE)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end TetrominoDeposition.Ages.Diagram
