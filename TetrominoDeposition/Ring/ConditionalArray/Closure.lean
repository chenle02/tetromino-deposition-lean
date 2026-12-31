/-
Le Chen. Passage array moments, all ordered pairs and the flat range. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.AllPairs
public import TetrominoDeposition.Ring.ConditionalArray.CostMoment
public import TetrominoDeposition.Ring.ConditionalArray.ContractRange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical Lift Confined Returns Passages

/-- Fix the constants of the confined join before choosing a window.
A failure probability of 1/4 suffices for the uniform range estimate.
The separate connection assertion allows any positive error probability. -/
theorem conditionalArray.{u} : ConditionalArray.{u} := by
  intro α ha
  refine ⟨(conditionalJoin.{u} α ha).1,?_⟩
  intro B t₀ a b R F c hr hab hb hub hF hc C d hC hd
  obtain ⟨K,p,hK,hp,hjoin⟩ := three_constants.{u} ha hr hF hc hC hd
  have hb₀ : 0 < b := hr.2.1.trans hab
  constructor
  · intro q hq
    obtain ⟨M₀,hM,hcost⟩ := cost_moment.{u} ha hr hK hp hF hc hq
    obtain ⟨L₀,H,h₀,hH,hpair⟩ :=
      all_pairs.{u} ha hr hb₀ hb hub hK hp hF hc (by norm_num : (0:ℝ) < 1/4)
    obtain ⟨D,hD,hrange⟩ := range_bound.{u} hq hM hH
    refine ⟨L₀,max M₀ D,h₀,hM.trans_le (le_max_left _ _),?_⟩
    intro Ω _ P _ N M hm v hpen hj L _ hL T hT hA t u htu s W X Y e
    have hL' : 3 ≤ L := by omega
    have hB := hr.2.2.2.1 T hT
    have h := hjoin Ω P N M hm hpen hj L hL'
    have hx := hcost Ω P N M hm hpen L hL' h T hT hA
    have hor := hpair Ω P N M hm hpen L hL h T hT hA
    have hy := hrange (L:=L) hm hL' v T (B T) (zero_lt_one.trans_le (hr.1.trans hT)) hB hx
    have my : Measurable Y := range_read (slice_meas L hm t u)
    have hret (s t : Time) (hst : s ≤ t) (ht : (t:ℝ)-s = T) :
        1-1/4 ≤ P.real {ω | allPairs (sliceWord L (N ω) (M ω) s t) (v*((t:ℝ)-s)) (H*B T)} :=
      (hor s t hst (by rw [ht]; exact half_le_self ((zero_le_one.trans hr.1).trans hT))
        ht.le).2.2.1
    obtain ⟨hY,lY⟩ := hy hret t u htu
    refine ⟨?_,my,hY,lY.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hB.le)⟩
    intro hs
    obtain ⟨hX,lX⟩ := hx t u htu hs
    exact ⟨cost_read (slice_meas L hm t u) _,hX,
      lX.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB.le)⟩
  · intro ε he
    obtain ⟨L₀,H,h₀,hH,hpair⟩ := all_pairs.{u} ha hr hb₀ hb hub hK hp hF hc he
    refine ⟨L₀,H,h₀,hH,?_⟩
    intro Ω _ P _ N M hm v hpen hj L _ hL
    exact hpair Ω P N M hm hpen L hL (hjoin Ω P N M hm hpen hj L (by omega))

end TetrominoDeposition.Ring
