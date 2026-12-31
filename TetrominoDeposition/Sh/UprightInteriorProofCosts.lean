/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Slab estimates
at a general centre, as in UprightShellsProofPanel.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofModel
public import TetrominoDeposition.Sh.UprightOrdinaryProofRestriction

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ)

open Variables (Scales Shape)

open Graphical (Clocks Counts Time)
open PanelShift (slide carry)
open Sh.Upright.Slab (Aligned carry_finish carry_cost)

universe u

variable {S : Scales} {g : ℝ → ℝ} {F : Shape} {q l B₀ ε C u : ℝ} {m : ℕ}
  {n : Counts} {X : AxisZ} {a T : ℝ} {y : ℤ}

/-- Read the complete slab on the clock axis ending one unit after the
right face. Both directions use the same alignment on all layers. -/
lemma compareCost (geom : Sh.Upright.Geometry) (hg : Dual.Standing S g)
    (hc : Sh.Upright.cone g q l) (hf : F.Valid S g B₀)
    (hq : F.q ≤ q) (hl : F.slope ≤ l) (hε : ε ≤ 1)
    (hn : Graphical.good n) (ha : Aligned n X (a+T+1))
    (h : Sh.Upright.CostComparison S g q l ε C m 1 T y u n) :
    CostComparison S (g 0) F ε C m a T y u X := by
  have e := Sh.Upright.Ordinary.estimate geom hg hc hf hq hl hε hn h
  intro c d h₁ h₂ h₃ h₄ h₅ i j
  let r := a+T+1
  have ht : time d < r := h₄.trans_lt (lt_add_one _)
  have hA : -(((1:Time):ℝ)+T) ≤ time (slide (-r) c) := by
    change _ ≤ time c + -(a+T+1)
    rw [NNReal.coe_one]
    linarith
  have hB : time (slide (-r) d) ≤ -(((1:Time):ℝ)+T) + T := by
    change time d + -(a+T+1) ≤ _
    rw [NNReal.coe_one]
    linarith
  have hlt : time (slide (-r) c) < time (slide (-r) d) := add_lt_add_left h₅ _
  have htime : time (slide (-r) d) - time (slide (-r) c) =
      time d - time c := add_sub_add_right_eq_sub _ _ _
  have he := e.positive _ _ (HistoryJoin.slide_layer h₁) (HistoryJoin.slide_layer h₂)
    hA hB hlt i j
  simp only [htime] at he
  constructor
  · intro p hp
    have hq' := ha.pull ht hp.1
    have hlow := he.1 _ ⟨hq',hp.2.1,(carry_finish _ _).trans hp.2.2⟩
    rw [carry_cost] at hlow
    exact hlow
  · intro hcone hlen
    obtain ⟨p,hp,hprice⟩ := he.2 hcone hlen
    obtain ⟨w,hw,hi,hj,hcost⟩ := ha.push ht ⟨p,hp.1,hp.2.1,hp.2.2,hprice⟩
    exact ⟨w,⟨hw,hi,hj⟩,hcost⟩

/-- Obtain a valid shape on the given scales before fixing any cylinder. -/
lemma costs {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) (paths : Sh.UprightPaths.{u})
    (hg : Dual.Standing S g) (hc : Sh.Upright.SlabCosts.{u} S g) :
    Costs (P.prod P) (Sh.Upright.Slab.two N) S g := by
  obtain ⟨B,hB,h⟩ := Sh.Upright.Ordinary.smaller hg
  refine ⟨B,hB,fun ε hε => ?_⟩
  obtain ⟨q,l,C,k,hq,hC,hk,hh⟩ := hc ε hε
  obtain ⟨F,hF,hFq,hFl⟩ := h q l hq
  refine ⟨F,C,k,hF,hC,hk,?_⟩
  intro T hT a y u hu
  refine (Sh.Upright.Slab.model hn).use_slab paths
    (hh 1 T y u (hg.physical.t₀_ge.trans hT) hu) (a+T+1) ?_
  exact fun _ _ hgood ha he => compareCost paths.geometry hg hq hF hFq hFl
    (by linarith [hε.2]) hgood ha he

end TetrominoDeposition.Shells.Interior.BarIn
