/-
Le Chen. One pair of factors for the fixed-count estimates. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FixedTable.Rows
public import TetrominoDeposition.Ring.FixedTable.Widths
public import TetrominoDeposition.Ring.FixedVariances.Closure
public import TetrominoDeposition.Ring.PoissonEstimates.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical PoissonEstimates
attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- Use the count range at exponents one and two. The two variance
bounds use the same noise tolerance at t and T. -/
lemma fixedTable_of.{u} (range : CountRange.{u}) : FixedTable.{u} := by
  intro α ha B t₀ a b R F c hr hab hb hu hF hc C p hC hp δ t₁ q hδ hq noise
    Ω _ P _ N M hm _ pen join short
  let d : Data := ⟨α,ha,B,t₀,a,b,R,F,c,hr,hab,hb,hu,hF,hc,C,p,hC,hp,δ,t₁,q,hδ,hq⟩
  have v : Valid d P N M := ⟨hm,pen,join,short⟩
  obtain ⟨s,m,x,X,hs,hm₀,hx,hX,pois⟩ := (poissonEstimates.{u} α ha).2 B t₀ a b R F c
    hr hab hb hu hF hc C p hC hp δ t₁ q hδ hq
  obtain ⟨η,l,A,hη,hl,hA,vars⟩ := fixedVariances.{u} α B x X hx hX
  obtain ⟨u₀,hnoise⟩ := noise η hη
  obtain ⟨ε,hε,hε₁,small⟩ := small_time hr hl (hl.trans_le hA)
  obtain ⟨o,w,W,_,hw,_,width⟩ := FixedTable.wide.{u} range d noise hε
  let k := min (l/2) w
  let K := max A W
  have hk : 0 < k := lt_min (half_pos hl) hw
  have hkK : k ≤ K :=
    (min_le_left _ _).trans (((half_le_self hl.le).trans hA).trans (le_max_left _ _))
  refine ⟨max m o, max s u₀, k, K, hk, hkK, ?_⟩
  intro L _ hL T hT he S _ Q _ Z hz n ht
  obtain ⟨hmL,hoL⟩ := max_le_iff.mp hL
  obtain ⟨hsT,huT⟩ := max_le_iff.mp hT
  obtain ⟨hst,hut⟩ := max_le_iff.mp ht
  have hT₀ := hs.trans hsT
  have ht₀ := hs.trans hst
  have hA₀ := hr.2.2.2.1 T hT₀
  let t := (n:ℝ) / L
  have hbt := hr.2.2.2.1 t ht₀
  have ht₁ : 1 ≤ t := hr.1.trans ht₀
  have ht' := zero_le_one.trans ht₁
  have hW (h : t ≤ T) : (B t)^2 ≤ (L:ℝ) :=
    (pow_le_pow_left₀ hbt.le (hr.2.2.2.2.1 ht₀ hT₀ h) 2).trans_eq he
  have tab := (pois Ω P N M hm pen join short L hmL T hT₀ he).2.2
  have htNN : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht'
  have htab := (tab t.toNNReal).2 (hst.trans_eq htNN.symm)
  rw [htNN] at htab
  obtain ⟨stats,early,late⟩ := vars L (hm₀.trans hmL) T (hr.1.trans hT₀) hA₀ he n
    ht₁ hbt (fun h => ⟨hW h,hnoise t hut⟩) (fun _ => by rw [← he]; exact hnoise T huT)
    Ω P _ (tab t.toNNReal).1 htab S Q Z hz
  refine FixedTable.rows (zero_lt_one.trans_le (hr.1.trans hT₀)) ht' hε₁ hl hw
    (min_le_left _ _) (min_le_right _ _) (le_max_left _ _) (le_max_right _ _)
    stats early late hW ?_ ?_
  · intro h h'
    exact (small T t ht₀ h h').trans_eq (congrArg (fun z => l/2 * z) he)
  · exact width Ω P N M v L hoL T hT₀ he (fun r => (tab r).1) S Q Z hz n stats

end TetrominoDeposition.Ring
