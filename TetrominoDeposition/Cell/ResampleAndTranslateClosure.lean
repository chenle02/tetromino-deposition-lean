/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.ComparisonEpoch

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem resampleAndTranslate : ResampleAndTranslate.{v} := by
  intro α hα Ω _ P _ N M hc v a c ha hc' ha' hm
  obtain ⟨ρ,hρ,hr,J,hj,hj'⟩ := build_model hc
  have hv : v = velocity ρ frames (marks ∘ flags) := velocity_model hc hr
  rw [hv] at ha' hm ⊢
  obtain ⟨C,hC,hh⟩ := comparison_epoch hα hr a c ha hc' ha' hm
  refine ⟨2*C+110,by linarith,?_⟩
  filter_upwards [hh] with B hb
  intro A R q
  filter_upwards [hb] with X hx
  intro T hT K ζ hK hz hz' H hk w r hw S W π D F
  have hk' : H.K ∈ usable ρ frames flags H a q := usable_model (H:=H) hc hr hk
  have hd := hx T hT K ζ hK hz hz' hk' w r hw
  constructor
  · intro s hs i j hi hj₀ t N' M' hc₀ D' he
    obtain ⟨L,hl,hl'⟩ := onto_model hc₀ hr
    exact resample_estimate (U:=D) (V:=D') hr hd hs hi hj₀ hj hl hj' hl' he
  intro t s b d ht hu hU he k hk₀
  exact translate_estimate (D:=D) hr hd hj hj' ht hu hU he hk₀

end TetrominoDeposition.Cell
