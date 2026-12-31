/-
Le Chen. Simultaneous confined connections on the line and at both ring widths. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.ConditionalJoin.Bound
public import TetrominoDeposition.Ring.ConditionalJoin.Constants
public import TetrominoDeposition.Ring.ConditionalJoin.Transfer
public import TetrominoDeposition.Ring.ConditionalBox.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical Connections

/-- At a deterministic time shift, use the unconfined connections and
rule out distant visits. Transfer the entire family of confined paths
to the two ring words on the same sample. -/
theorem conditionalJoin.{u} : ConditionalJoin.{u} := by
  intro α ha
  obtain ⟨exist,box⟩ := conditionalBox.{u}.2 α ha
  refine ⟨exist,?_⟩
  intro B t₀ a R A c hr hA hc D C p hD hC _
  obtain ⟨L,hL,hbox⟩ := box B t₀ a R A c hr hA hc
  obtain ⟨r,d₀,hpos,h₀,hcharge⟩ := Escape.parameters hL
  obtain ⟨K,q,hDK,hq,hK,hbound⟩ := choose_constants (p:=p) hr.1 h₀ hD hC hL hpos
  refine ⟨K,q,hDK,hq,?_⟩
  intro Ω _ P _ N M hm v hp hj s t hst z u hu ht T b I J h F
  obtain ⟨ht₀,hd,hD',he,hr'⟩ := hbound u hu
  have hlarge := ht₀.trans ht
  have hb := hr.2.2.2.1 _ hlarge
  have hx := transfer ha hm hst z (D*b^2) (K*b^2*u^q) h
  refine ⟨hx.1,?_,hx.2⟩
  apply line_bound (z:=z) hm hj hst ht hb hu hC hL hK h₀ hcharge hd hD' he hr'
  intro b' R' w hR hw
  exact (hbox Ω P N M hm hp s t hst hlarge z R' w hR hw).2

end TetrominoDeposition.Ring
