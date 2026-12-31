/-
Le Chen. P:sh-chord B1. Measurable simultaneous bounds for every path. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.GainLists
public import TetrominoDeposition.Sh.ChordEdge.Boxes.Spans

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

open Link.MarkReplace
open Edge (row rev maxSum listOf signedBall listConst)

variable {μ : Measure Mark} {Q : Measure Film} [IsProbabilityMeasure Q]
  {f : Film} {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time} {x y z q : ℤ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {B : Ω → Marks} {g : Ω → Film}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

open scoped Topology

omit [IsProbabilityMeasure μ] in
lemma travel_good (ht : TravelTail μ P N B D 1) (hd : 0 ≤ D) :
    ∀ᶠ r : ℝ in atTop, ∀ k : ℕ, 1 ≤ k →
      AtLeast P (15/16) fun ω => ∀ x q, Chain (N ω) (B ω) (chordTime μ r) k x q →
        travel r k x ≤ D * k := by
  have hl : Tendsto (fun r => D * Real.exp (-r)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul D
  filter_upwards [hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16)),
    eventually_ge_atTop 1] with r hr h1
  intro k hk
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hb : D * Real.exp (-(1 * k * r)) ≤ 1 - 15/16 := by
    refine le_trans ?_ (hr.le.trans (by norm_num : (1:ℝ)/16 ≤ 1-15/16))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith : -(1 * k * r) ≤ -r)) hd
  refine AtLeast.of_outer ((ht r h1 k hk).trans hb) (ae_of_all _ ?_)
  exact fun _ hw x q hx => le_of_not_gt fun hu => hw ⟨x,q,hx,hu⟩

lemma spans (hμ : 0 < chordClock μ) (h : Inputs μ P N B) (hc : Inputs μ Q frames labels)
    (hg : MeasurePreserving g P Q) (he : ∀ᵐ ω ∂P, tape (g ω) = (N ω,B ω))
    (hr : 1 ≤ r) (D : ℝ) (hk : 1 ≤ k) :
    AtLeast P (31/32) fun ω => ∀ x q, Chain (N ω) (B ω) (chordTime μ r) k x q →
      travel r k x ≤ D * k → (∑ j ∈ Finset.range k, max (|disp r x j| - 1) 0) ≤
        cost D * reachSize r * k := by
  have hr' := zero_lt_one.trans_le hr
  have hm (i : ℤ) : Monotone (overshoot r i) := fun _ _ _ => le_rfl
  have hu (u : ℝ) (hp : 0 < u) :
      P {ω | u < max (field g (chordTime μ r) ⌊r⌋₊ 0 (overshoot r) 0 ω) 0} ≤
        ENNReal.ofReal ((reachSize r / u) ^ (2 * 40)) := by
    simpa only [lt_max_iff,not_lt_of_ge hp.le,or_false] using!
      overshoot_tail hμ h hc hg he hr hp
  have ha := list_control hc hg he hr D hk hm
    (φ:=fun u => max u 0) (fun _ _ h => max_le_max h le_rfl) (fun _ => le_max_right _ _)
    (by fun_prop) (by norm_num : 2 ≤ (40:ℕ)) (reachSize_pos hr') hu
  refine ha.weaken le_rfl ?_
  intro ω hw x q hx hd
  simpa only [overshoot,disp,abs_div,abs_of_pos hr',Int.cast_sub,max_assoc,max_self]
    using hw x q hx hd

theorem list_bounds (hμ : 0 < chordClock μ) (h : Inputs μ P N B) (hs : Sizes μ P N B v)
    (ht : TravelTail μ P N B D 1) (hd : 0 ≤ D) :
    ListBounds μ P N B v D (cost D) := by
  obtain ⟨Q,hQ,hc,g,hg,he⟩ := build_model h
  intro ε hε
  have hl : Tendsto (fun r => cost D * reachSize r) atTop (𝓝 0) := by
    simpa only [mul_zero] using reachSize_limit.const_mul (cost D)
  filter_upwards [travel_good ht hd,hl.eventually (gt_mem_nhds hε),eventually_ge_atTop 1]
    with r ha hb h1
  intro T hT k hk
  have hu := (gains hc hg he hs h1 hT D hk).both (spans hμ h hc hg he h1 D hk)
    (c:=15/16) (by norm_num)
  refine ((ha k hk).both hu (c:=7/8) (by norm_num)).weaken le_rfl ?_
  rintro ω ⟨ha',hu',hw⟩ x q hx
  have hd' := ha' x q hx
  exact ⟨hd',hu' x q hx hd',(hw x q hx hd').trans
    (mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg k))⟩

end TetrominoDeposition.Sh.ChordEdge.Boxes
