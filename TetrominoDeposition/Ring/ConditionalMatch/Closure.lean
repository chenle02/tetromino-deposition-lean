/-
Le Chen. Matching the line length to the ring circumference. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalMatch.Continuity
public import TetrominoDeposition.Ring.ConditionalMatch.Selection
public import TetrominoDeposition.Ring.ConditionalMatch.Early
public import TetrominoDeposition.Ring.ConditionalMatch.Velocity

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

open Matching

/-- Conditional on the first ratios, select the times before choosing
a velocity. Only the last clause needs the line inverse identity. -/
theorem conditionalMatch : ConditionalMatch := by
  intro B t₀ a R hr
  have hc := continuous_scale hr
  have hg := scale_atTop hr
  have hp := hr.2.2.2.1
  have hm := hr.2.2.2.2.1
  obtain ⟨T,ht,hmatch⟩ := select_times hc hg hm
  refine ⟨hc,hg,T,ht,?_⟩
  intro L hL
  obtain ⟨hT,hb⟩ := hmatch L hL
  obtain ⟨hw,he⟩ := early_window hm hp hT hb
  refine ⟨hT,hp _ hT,hw,hb,he,?_⟩
  intro v hv
  exact velocity_gap hp (zero_lt_one.trans_le (hr.1.trans hT)) hT hb hv

end TetrominoDeposition.Ring
