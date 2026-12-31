/-
Le Chen. T:sh-order, I10f. Positive flat speed from one site in unit time. Book, Chapters
16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightLocalProofTravel
public import TetrominoDeposition.Sh.UprightLocalProofPositive

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.LocalBox

open Graphical Shells
open Anchor (Span axis pre post)

universe u

/-- The speed input only asserts nonnegativity outright. The lower
bound is needed only if there exists a realization of the clocks. -/
lemma speed_pos (paths : UprightPaths.{u}) {g : ℝ → ℝ} (h : Speed.{u} g)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) : 0 < g 0 := by
  have bound : ∀ᵐ ω ∂P,
      (3/4:ℝ)*(↑(N ω 0 1 - N ω 0 0) : ℝ) ≤ Upright.field N 1 0 0 ω := by
    filter_upwards [(paths.search.2 Ω P N hn).1] with ω hω
    have h₀ : (0 : Time) ≤ 1 := zero_le_one
    obtain ⟨p,hp,hs,hp'⟩ := collect hω.1.1 (Anchor.span_pre h₀)
      (show time (pre 0) = -((0 : Time):ℝ) from rfl) le_rfl
      (show N ω 0 1 - N ω 0 0 = N ω 0 1 - N ω 0 0 from rfl)
    have hmax := ((paths.agreement _ hω.1).2 0 1 h₀ 0).2.2 0
    exact hp'.trans (hmax.2 ⟨p,hp,hs,by simp [tilted]⟩)
  have hnonneg : 0 ≤ᵐ[P] Upright.field N 1 0 0 :=
    bound.mono fun ω hω => le_trans (show (0:ℝ) ≤ _ from by positivity) hω
  have hsup : 0 < P (Function.support (Upright.field N 1 0 0)) := by
    refine (inc_pos hn 0 (zero_lt_one : (0:Time) < 1) 1).trans_le (measure_mono_ae ?_)
    filter_upwards [bound] with ω hω hr
    rw [hr] at hω
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hω)
  obtain ⟨hi,hm,_⟩ := (h.2.2.2 Ω P N hn).2 0
  have hpos := (integral_pos_iff_support_of_nonneg_ae hnonneg (hi 1 0)).mpr hsup
  simpa using hpos.trans_le (hm 1)

end TetrominoDeposition.Sh.Upright.LocalBox
