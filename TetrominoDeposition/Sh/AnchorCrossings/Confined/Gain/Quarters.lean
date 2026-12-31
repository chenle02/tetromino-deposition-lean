/- Le Chen. D1–D3, IV.1. Connect both end intervals to one return on the middle half. Adapted
from Shells.GainConfined for square rewards. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.ReturnEvent
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Connect
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Exit
public import TetrominoDeposition.Shells.Variables.ScaleRatios
public import TetrominoDeposition.Shells.Interior.ExitOne

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Confined.Gain

open Graphical (Counts Clocks)
open Shells Shells.Diameter
open Cell (AxisZ Tag)
open Refill (cost)
open Variables (Scales Shape)

open Interior (exit_tail)
open GainLaw (Regular)

/-- The three probabilities below are all taken on measurable events.
Apply the clock law first at the first cut, then at the second. -/
lemma join_quarters {μ : Measure AxisZ} [IsProbabilityMeasure μ]
    (reg : Regular μ) (law : ClockLaw μ) (cut : ∀ X, RegularAxis X → Cutting X)
    {s t a v r L b q : ℝ} {I : Set ℤ} {z : ℤ}
    (hs : 0 < s) (ht : s + 2*s + s = t) (hq : 0 < q) (hb : r + L + r ≤ b)
    (left : 1/2 ≤ odds μ a s v r I {z})
    (mid : q ≤ odds μ (a+s) (2*s) v L {z} {z})
    (right : 1/2 ≤ odds μ (a+(s+2*s)) s v r {z} I) :
    q/4 ≤ odds μ a t v b I I := by
  have h₁ : 1/2*q ≤ odds μ a (s+2*s) v (r+L) I {z} :=
    (mul_le_mul left mid hq.le (by unfold odds; exact measureReal_nonneg)).trans
      (odds_mul reg law cut hs (by positivity))
  have h₂ : 1/2*q*(1/2) ≤ odds μ a (s+2*s+s) v (r+L+r) I I :=
    (mul_le_mul h₁ right (by norm_num) (by unfold odds; exact measureReal_nonneg)).trans
      (odds_mul reg law cut (by positivity) hs)
  rw [ht, show 1/2*q*(1/2) = q/4 by ring] at h₂
  refine h₂.trans (odds_le reg fun X _ h i hi j hj => ?_)
  obtain ⟨p,hp,h1,h2,h3⟩ := h i hi j hj
  exact ⟨p,hp,h1,h2,h3.trans hb⟩

/-- Width at the full duration and the cost of the two outer quarters. -/
lemma quarter_scales {S : Scales} {v : ℝ → ℝ} (hS : S.Physical v)
    {s t G : ℝ} (hs : S.t₀ ≤ s) (ht : t = 4*s) (hG : 0 < G) :
    S.W t ≤ 4*S.W s ∧
      G*S.B s + -((2+2*G)*S.B (2*s)) + G*S.B s ≤ -S.B t := by
  have hs' := hS.t₀_pos.trans_le hs
  have hw := hS.upperWidth hs (show s ≤ t by linarith)
  rw [show t/s = 4 by rw [ht, mul_div_cancel_right₀ _ hs'.ne']] at hw
  refine ⟨hw,?_⟩
  have hm : S.B s ≤ S.B (2*s) := hS.mono (mem_Ioi.mpr hs')
    (mem_Ioi.mpr (by positivity)) (by linarith)
  have hb : S.B t ≤ 2*S.B s := by
    change S.B t ^ 2 ≤ 4 * S.B s ^ 2 at hw
    exact (sq_le_sq₀ (hS.pos t (by linarith)).le
      (mul_nonneg (by norm_num) (hS.pos s hs').le)).mp (by nlinarith)
  linarith [mul_le_mul_of_nonneg_left hm hG.le]

/-- The outer connections all hold on the same event on each quarter.
The estimate on exits is used only once, on the full duration. -/
theorem unit_gain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → AxisZ} (mf : Measurable f) (reg : ∀ᵐ w ∂P, RegularAxis (f w))
    (cut : ∀ X, RegularAxis X → Cutting X) (law : ClockLaw (P.map f))
    {S : Scales} {v : ℝ → ℝ} (hS : S.Physical v) (hc : Costs P f S v)
    (ret : ∀ H : ℝ, 0 < H → ∃ q t₁ : ℝ, 0 < q ∧ S.t₀ ≤ t₁ ∧
      ∀ t : ℝ, t₁ ≤ t → ∀ (a : ℝ) (z : ℤ),
        q ≤ odds (P.map f) a t (v 0) (-(H*S.B t)) {z} {z}) :
    ∃ D p t₁ : ℝ, 1 < D ∧ 0 < p ∧ S.t₀ ≤ t₁ ∧
      ∀ t : ℝ, t₁ ≤ t → ∀ (a : ℝ) (z : ℤ),
        p ≤ P.real {w | AllPairs S (v 0) D t a z (f w)} := by
  have hm : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  obtain ⟨B₀,_,hcost⟩ := hc
  obtain ⟨F,C,k,hF,hC,_,hprob⟩ := hcost (1/8) (by constructor <;> norm_num)
  obtain ⟨u,hu,hsmall⟩ := exit_tail hC (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨G,hG,hconn⟩ := connect (ε := 1/8) hS hF (by norm_num) hC hu k 4 (by norm_num)
  obtain ⟨q,t₁,hq,ht₁,hret⟩ := ret (2+2*G) (by positivity)
  obtain ⟨u',hu',htail⟩ := exit_tail hC (show 0 < q/8 by positivity)
  obtain ⟨D,hD,_,hrange⟩ := stay_in_box (ε := 1/8) hS hF (by norm_num) (by norm_num)
    hC hu' k 1 0 zero_le_one
  obtain ⟨s₀,h₀⟩ := eventually_atTop.mp ((hconn.and hrange).and (eventually_ge_atTop t₁))
  have ht₀ := hS.t₀_pos
  refine ⟨D,q/8,4*max s₀ S.t₀,hD,by positivity,by linarith [le_max_right s₀ S.t₀],?_⟩
  intro t ht a z
  let s := t/4
  have hs : max s₀ S.t₀ ≤ s := by dsimp [s]; linarith
  have hs₀ := (le_max_left _ _).trans hs
  have hs₁ := (le_max_right _ _).trans hs
  have hs' := ht₀.trans_le hs₁
  have ht' : t = 4*s := by dsimp [s]; ring
  have htS : S.t₀ ≤ t := by linarith
  obtain ⟨⟨conn,-⟩,hwait⟩ := h₀ s hs₀
  obtain ⟨hw,hb⟩ := quarter_scales hS hs₁ ht' hG
  let I := siteWindow z (S.W t)
  have hz : ({z} : Set ℤ) ⊆ I := by
    rintro i rfl
    change |(i:ℝ)-i| ≤ S.W t
    rw [sub_self,abs_zero]
    exact sq_nonneg _
  have quarter (b : ℝ) {I₁ I₂ : Set ℤ} (hi : I₁ ⊆ I) (hj : I₂ ⊆ I) :
      1/2 ≤ odds (P.map f) b s (v 0) (G*S.B s) I₁ I₂ := by
    refine outer_quarter mf reg ((hprob s hs₁ b z u hu).trans hsmall) ?_
    intro w hok i hi' j hj'
    obtain ⟨p,hp,h1,h2,h3⟩ := conn b z _ (not_not.mp hok) i j
      (le_trans (hi hi') hw) (le_trans (hj hj') hw)
    exact ⟨p,⟨hp,fun _ _ => mem_univ _⟩,h1,h2,h3⟩
  have hsum := join_quarters (GainLaw.regular mf reg) law cut hs' (show s+2*s+s = t by linarith)
    hq hb (quarter a subset_rfl hz) (hret (2*s) (by linarith) (a+s) z)
    (quarter (a+(s+2*s)) hz subset_rfl)
  refine allPairs_bound mf reg ((hprob t htS a z u' hu').trans htail) hsum ?_
  intro w hw' hok p hp hi hc'
  have bound := (h₀ t (by linarith)).1.2 a z (f w) (cut _ hw') (not_not.mp hok)
  refine bound p hp.1 ?_ ?_ ?_ ?_
  · rw [hp.2.1]; exact le_rfl
  · rw [hp.2.2]; exact le_rfl
  · rw [one_mul]; exact hi
  · linarith [hS.pos t (ht₀.trans_le htS)]

end TetrominoDeposition.Sh.Crossing.Confined.Gain
