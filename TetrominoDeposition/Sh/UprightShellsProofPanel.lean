/-
Le Chen. T:sh-order, I10g. P:sh-bar-count IV.2. Book, Chapter 20. Backward ages and both
faces of a shell.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofMovedLaw
public import TetrominoDeposition.Sh.UprightOrdinaryProofRestriction

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.BarSwap

open Cell (AxisZ)
open Graphical (Counts Time)
open PanelShift (slide carry)
open Sh.Upright.Slab (Aligned carry_finish carry_cost)

variable {S : Scales} {g : ℝ → ℝ} {F : Shape} {q l B₀ ε C u : ℝ} {m : ℕ}
  {n : Counts} {I : Band} {X : AxisZ}

/-- Pull the lower-bound path back to the one-sided sample, and
push a witnessing path for the upper bound forward. At positive
duration either endpoint can be a before or an after layer. -/
lemma compare (geom : Sh.Upright.Geometry) (hg : Dual.Standing S g)
    (hc : Sh.Upright.cone g q l) (hf : F.Valid S g B₀)
    (hq : F.q ≤ q) (hl : F.slope ≤ l) (hε : ε ≤ 1)
    (hn : Graphical.good n) (ha : Aligned n X (origin I))
    (h : Sh.Upright.CostComparison S g q l ε C m 1 (span I) 0 u n) :
    Slab S (g 0) F ε C m I u X := by
  have e := Sh.Upright.Ordinary.estimate geom hg hc hf hq hl hε hn h
  intro a b h₁ h₂ h₃ h₄ h₅ i j
  have ht : time b < origin I := h₄.trans_lt (lt_add_one _)
  have hA : -(((1:Time):ℝ)+span I) ≤ time (slide (-(origin I)) a) := by
    change _ ≤ time a + -(right I + 1)
    rw [NNReal.coe_one]
    linarith [Costs.right_eq I]
  have hB : time (slide (-(origin I)) b) ≤ -(((1:Time):ℝ)+span I) + span I := by
    change time b + -(right I + 1) ≤ _
    rw [NNReal.coe_one]
    linarith
  have hlt : time (slide (-(origin I)) a) < time (slide (-(origin I)) b) :=
    add_lt_add_left h₅ _
  have htime : time (slide (-(origin I)) b) - time (slide (-(origin I)) a) =
      time b - time a := add_sub_add_right_eq_sub _ _ _
  have he := e.positive _ _ (HistoryJoin.slide_layer h₁) (HistoryJoin.slide_layer h₂)
    hA hB hlt i j
  simp only [htime,Interior.allowance, sub_zero] at he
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

end TetrominoDeposition.Shells.Variables.BarSwap
