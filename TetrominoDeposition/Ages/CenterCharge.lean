/-
Le Chen. Remove the two terminal excesses before separating success and failure. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.OutputCharge
public import TetrominoDeposition.Ages.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω]

def excessScore (X : Diagram Ω) (u T z : ℝ) (i : ℤ) (ω : Ω) : ℝ :=
  max (X.score z T u i ω - T*X.speed u) 0

def centerCharge (X : Diagram Ω) (u T z : ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  X.badCharge u T z N ω - 4*(X.excessScore u T z 0 ω + X.excessScore u T z N ω)

lemma centerCharge_le (X : Diagram Ω) (u T z : ℝ) (N : ℕ) (ω : Ω) :
    X.centerCharge u T z N ω ≤ X.badCharge u T z N ω :=
  sub_le_self _ (mul_nonneg (by positivity) (add_nonneg (le_max_right _ _) (le_max_right _ _)))

variable {X : Diagram Ω} {a c C u T z : ℝ}

/-- The straight mean is at most the speed line, so each positive excess
is bounded in mean by the absolute fluctuation at age T. -/
lemma excess_score (h : LineInput.{v}) (hs : X.ScoreBounds a c C) (hu : |u| ≤ a)
    (hT : 1 ≤ T) (z θ : ℝ) (i : ℤ) :
    Integrable (X.excessScore u T z i) X.law ∧
    (∫ ω, X.excessScore u T z i ω ∂X.law) ≤ X.envelope u θ T := by
  have hi : Integrable (X.excessScore u T z i) X.law :=
    ((X.score_integrable h z T u i).sub (integrable_const _)).sup (integrable_const 0)
  have hm := ((hs.1 u (hu.trans (le_add_of_nonneg_right zero_le_one))).1 T
    (zero_le_one.trans hT)).2.1
  have ha : Measurable (fun b : ℝ => |b - X.mean T u|) :=
    continuous_abs.measurable.comp (measurable_id.sub measurable_const)
  have he := ((X.score_law h z T u i).comp ha).integral_eq
  have hb : (∫ ω, X.excessScore u T z i ω ∂X.law) ≤ X.fluct T u := by
    refine le_trans ?_ he.le
    refine integral_mono hi ((X.score_integrable h z T u i).sub (integrable_const _)).abs ?_
    exact fun _ => max_le ((sub_le_sub le_rfl hm).trans (le_abs_self _)) (abs_nonneg _)
  have hl := le_envelope (θ := θ) hs hu (right_mem_Icc.mpr hT)
  rw [div_self (zero_lt_one.trans_le hT).ne',Real.one_rpow,mul_one] at hl
  exact ⟨hi,hb.trans ((le_add_of_nonneg_left zero_le_one).trans hl)⟩

lemma center_charge (h : LineInput.{v}) (hs : X.ScoreBounds a c C) (hu : |u| ≤ a)
    (hT : 1 ≤ T) (_hz : 0 ≤ z) (θ : ℝ) (N : ℕ) :
    Integrable (X.centerCharge u T z N) X.law ∧
    (N:ℝ)*X.ageDistance u (T+z) T ≤ 2*(X.mean (T+z) u-X.mean z u-X.mean T u) +
      (∫ ω, X.centerCharge u T z N ω ∂X.law) + 8*X.envelope u θ T := by
  obtain ⟨i₀,h₀⟩ := excess_score h hs hu hT z θ 0
  obtain ⟨i₁,h₁⟩ := excess_score h hs hu hT z θ N
  have i₂ : Integrable (fun ω => X.excessScore u T z 0 ω + X.excessScore u T z N ω)
      X.law := i₀.add i₁
  have ib := X.badCharge_integrable h u T z N
  refine ⟨ib.sub (i₂.const_mul 4),?_⟩
  unfold centerCharge
  rw [integral_sub ib (i₂.const_mul 4),integral_const_mul,integral_add i₀ i₁]
  obtain ⟨iv,hv⟩ := X.changed_variation h u T z N
  obtain ⟨ix,hx⟩ := X.changed_score h u T z 0
  obtain ⟨iy,hy⟩ := X.changed_score h u T z N
  have idiff : Integrable (fun ω => X.changedVariation u T z N ω - X.changedScore u T z 0 ω)
      X.law := iv.sub ix
  unfold badCharge
  rw [integral_sub idiff iy,integral_sub iv ix,hv,hx,hy]
  linarith only [h₀,h₁]

end TetrominoDeposition.Ages.Diagram
