/-
Le Chen. Local moment estimates at every admissible multiplier. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.DeficitEstimate
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C u p r θ T K γ M cap : ℝ}

def LocalMoments (X : Diagram Ω) (M u r D w : ℝ) : Prop :=
  (∀ p ∈ Icc 0 r,
    (∫ ω, |X.score 0 p u 0 ω - p * X.speed u| ∂X.law) ≤ M*D) ∧
  Integrable (X.shortfall u r) X.law ∧
  (∫ ω, X.shortfall u r ω ∂X.law) ≤ D ∧
  Integrable (fun ω => (X.rise u r w ω)^2) X.law ∧
  (∫ ω, (X.rise u r w ω)^2 ∂X.law) ≤ D^2

lemma admissible_at (ha : X.Admissible u θ cap T K) (hr : r ∈ Icc 1 T) :
    let D := X.budget u θ T K r
    let w := X.localWidth u θ cap T K r
    Integrable (X.shortfall u r) X.law ∧
    (∫ ω, X.shortfall u r ω ∂X.law) ≤ D ∧
    Integrable (fun ω => (X.rise u r w ω)^2) X.law ∧
    (∫ ω, (X.rise u r w ω)^2 ∂X.law) ≤ D^2 := by
  obtain ⟨hi,hj,hb⟩ := ha.2 r hr
  refine ⟨hi,(le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hb,hj,?_⟩
  have h₀ : 0 ≤ (∫ ω, X.shortfall u r ω ∂X.law) :=
    integral_nonneg fun _ => le_max_right _ _
  have h := (le_add_of_nonneg_left h₀).trans hb
  exact (Real.sqrt_le_iff.mp h).2

lemma admit_moments (hk : X.KernelInput) (hs : X.ScoreBounds a c C)
    (hv : X.SpeedInput a γ M) (hc : 0 < c) (hC : 0 < C) (hu : |u| ≤ a)
    (hθ : θ ∈ Ioo (0:ℝ) (1/4)) (ha : X.Admissible u θ cap T K) (hr : r ∈ Icc 1 T)
    {J : ℝ} (hJ : 2 ≤ J) (hJ₀ : 4*shortfallConstant a c C M ≤ J) :
    X.LocalMoments J u r (X.budget u θ T K r) (X.localWidth u θ cap T K r) := by
  refine ⟨?_,admissible_at ha hr⟩
  intro p hp
  have hD := budget_pos (θ := θ) hs hu ha.1 hr
  rcases le_total p 1 with h | h
  · have h₁ := (le_add_of_nonneg_right (X.fluct_nonneg r u)).trans
      (le_budget (θ := θ) hs hu ha.1 hr)
    exact (short_time_moment hk hs hv hc hC hu ⟨hp.1,h⟩).trans
      (hJ₀.trans (le_mul_of_one_le_right (by linarith only [hJ]) h₁))
  obtain ⟨hi,hm,_⟩ := (hs.1 u (hu.trans (le_add_of_nonneg_right zero_le_one))).1 p hp.1
  obtain ⟨hd,hf,_⟩ := admissible_at ha (show p ∈ Icc 1 T from ⟨h,hp.2.trans hr.2⟩)
  have hp' := budget_pos (θ := θ) hs hu ha.1 (show p ∈ Icc 1 T from ⟨h,hp.2.trans hr.2⟩)
  have hb := (one_le_div hp').mp (budget_ratio_bounds hs hu ha.1 h hp.2 hr.2 hθ.1 hθ.2).1
  exact (centred_moment hi hm hd).trans
    ((mul_le_mul_of_nonneg_left (hf.trans hb) (by norm_num : (0:ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_right hJ hD.le))

end Diagram

end TetrominoDeposition.Ages
