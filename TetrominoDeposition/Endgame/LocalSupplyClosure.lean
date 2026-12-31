/-
Le Chen. The local estimates on the line at the physical scale. Book, Chapter 16 (L:tt-local).
-/
module

public import TetrominoDeposition.Endgame.LocalSupplyTarget
public import TetrominoDeposition.Endgame.LocalClosure
public import TetrominoDeposition.Endgame.PenaltyTranslation.Proof
public import TetrominoDeposition.Gaussian.ProfileInputClosure

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Graphical Cell

universe u

/-- B is at least one, below t and comparable at t and 2t, for large t. -/
lemma line_scales {Ω : Type*} {v B : ℝ → ℝ} (h : PhysicalScaleProps v B)
    (N : Ω → Counts) (M : Ω → Bits) : Scales (lineData v B N M) := by
  obtain ⟨hpos, -, hmono, hlim, -, hup⟩ := h
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨Real.sqrt 2, Real.one_le_sqrt.mpr one_le_two, ?_⟩
  filter_upwards [hn.eventually (hlim.eventually_ge_atTop 1),
    hn.eventually_ge_atTop (max 1 (B 1 ^ 2))] with t h1 ht
  have ht1 : (1:ℝ) ≤ t := (le_max_left _ _).trans ht
  have ht2 : B 1 ^ 2 ≤ (t:ℝ) := (le_max_right _ _).trans ht
  have h0 : (0:ℝ) < t := by linarith
  have hle : B t ≤ t := by
    have h2 := (div_le_iff₀ (hpos 1 one_pos)).mp (hup 1 t one_pos ht1)
    rw [div_one] at h2
    have h3 : B 1 ≤ Real.sqrt t := Real.le_sqrt_of_sq_le ht2
    calc B t ≤ Real.sqrt t * B 1 := h2
      _ ≤ Real.sqrt t * Real.sqrt t := by gcongr
      _ = t := Real.mul_self_sqrt h0.le
  have h2t : (t:ℝ) ≤ 2 * t := by linarith
  have hm : B t ≤ B (2 * t) := hmono h0 (by simpa using h0) h2t
  have hr := (div_le_iff₀ (hpos t h0)).mp (hup t (2*t) h0 h2t)
  rw [mul_div_assoc, div_self h0.ne', mul_one] at hr
  have e : (lineData v B N M).B (2*t) = B (2 * t) := by simp [lineData]
  rw [e]
  exact ⟨h1, hle, h1.trans hm, hr⟩

theorem localSupply : LocalSupply.{u} := by
  intro α hα v B hv hB hT Ω _ P _ N M hM D
  have hvel : D.v = velocity P D.N (marks ∘ D.A) 0 := (congrFun (hv Ω P N M hM) 0).symm
  have hS : Scales D := line_scales hB N M
  obtain ⟨-, t₀, C, c, hC, hc, h⟩ := hT
  obtain ⟨hI, -, hF⟩ := h Ω P N M hM
  have hP : TerminalPenalty P D :=
    penaltyTranslation.{u} α Ω P D B t₀ C c hM (fun _ => rfl) hC hc hI
  have hFl : FlatTails P D := hF D rfl rfl rfl fun _ => rfl
  have hL : ∀ (μ : Gaussian.Law) [IsProbabilityMeasure μ], Oscillation μ → LocalBounds P D μ :=
    fun μ _ ho => conditionalLocal.{u} α hα Ω P D hM hvel hS hP hFl μ ho
  refine ⟨hvel, hS, hP, hFl, fun σ hσ => ?_, fun d ν _ hν => ?_⟩
  · have := hσ.1
    exact hL σ (Gaussian.profileSupply.{u}.1 α (v 0) σ hσ).2
  · exact hL ν (Gaussian.profileSupply.{u}.2.2 d ν hν)

end TetrominoDeposition.Endgame
