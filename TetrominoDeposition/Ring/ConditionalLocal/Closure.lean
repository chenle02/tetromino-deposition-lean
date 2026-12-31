/-
Le Chen. All subintervals at one site on the line and the two ring words. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLocal.Probability
public import TetrominoDeposition.Ring.ConditionalJoin.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical Confined Returns

/-- First fix the exponential tail, tested levels and total loss.
The local event then covers all endpoint cuts in the chosen realization. -/
theorem conditionalLocal.{u} : ConditionalLocal.{u} := by
  intro α ha
  obtain ⟨exist,join⟩ := conditionalJoin.{u} α ha
  refine ⟨exist,?_⟩
  intro B t₀ a R A c hr hA hc C p ε hC hp he
  obtain ⟨D,q,hD,hq,hjoin⟩ := join B t₀ a R A c hr hA hc 1 C p le_rfl hC hp
  obtain ⟨U,hU,htail⟩ := choose_tail hD he
  obtain ⟨m,ρ,F,S,hρ,hρ',_,hS,hlevels⟩ := scales hr hD hq hU
  let K := max 1 (totalCost m ρ F)
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K,S,hK,hS,?_⟩
  intro Ω _ P _ N M hm v hpen hj s t hst ht x b J X
  obtain ⟨k,hmk,hl,hcell⟩ := hlevels _ ht
  have hb : 0 < b := hr.2.2.2.1 _ (hS.trans ht)
  have hx : x ∈ J := by simp [J,sq_nonneg]
  have hspeed := Cell.speed_bounds (Cell.cell_inputs hm) .output 0
  have hv : 0 ≤ v := zero_le_one.trans hspeed.1
  have hv' : v ≤ 96 * Real.exp 1 :=
    hspeed.2.trans_eq (by rw [abs_zero,add_zero,mul_one])
  have hcost : 0 ≤ K*b := by positivity
  have hline : joinEstimate P N M B x v D q := by
    intro r u hru z hz hd
    exact (hjoin Ω P N M hm hpen hj r u hru x z hz hd).2.1
  have hbound := local_bound hm hst hv hv' hb hD hU hline hρ hρ' hmk hl hcell hK
    (le_max_right _ _)
  exact ⟨reader s t x J v (K*b),reader_meas s t x J v (K*b),line_reader hst hx hv hcost,
    (localData_meas J s t id).comp (hm.1.1.prodMk hm.2.1),hbound.trans htail,
    Returns.transfer hm hst x b hv hcost⟩

end TetrominoDeposition.Ring
