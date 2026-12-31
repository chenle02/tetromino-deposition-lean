/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. A single
simultaneous III.3 estimate bounds costs below on the whole band.
-/
module

public import TetrominoDeposition.Sh.UprightBandsProofTransfer
public import TetrominoDeposition.Shells.Interior.ExitAllowance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior.BarBand

open Cell (AxisZ)

open Variables (Scales)
open scoped Topology
open Diameter (slab)
open PanelShift (slide carry)
open Sh.Upright (panel inside SupportBounds SlabCosts)
open Sh.Upright.Slab (World shifted_panel carry_cost carry_finish)

universe u

variable {S : Scales} {g : ℝ → ℝ} {K δ t : ℝ}

lemma unit_panel (a : ℝ) (ht : 0 < t) :
    panel 1 1 t (slide (-(a+t+1)) (before a)) (slide (-(a+t+1)) (after (a+t))) := by
  simpa only [one_mul] using
    (shifted_panel (e := a) (M := 1) (t := t) (a := before a) (b := after (a+t))
      (.inl rfl) (.inr (.inl rfl)) rfl (by rw [one_mul]; rfl) (by positivity))

lemma panel_inside {a b : Layer} (h : panel 1 1 t a b) :
    inside 1 t a b ∧ time b - time a = t := by
  obtain ⟨hs,ha,hb⟩ := h
  rw [one_mul] at ha
  exact ⟨⟨hs,ha.ge,hb.le⟩,by rw [ha,hb]; ring⟩

def Lower (v a t R : ℝ) (I : Set ℤ) (X : AxisZ) :=
  ∀ p, slab a t X p → p.start ∈ I → -R ≤ p.bandCost v

/-- A lower bound for all crossings starting in the window. The endpoint
can be arbitrarily far away. In the allowance we use the nearer endpoint. -/
lemma lower (paths : Sh.UprightPaths.{u}) (hS : S.Physical g)
    (hs : SupportBounds S g) (hc : SlabCosts.{u} S g) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t : ℝ in atTop, ∀ (a : ℝ) (y : ℤ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : Ω → AxisZ}, World P X →
        P.real {ω | ¬ Lower (g 0) a t (R*S.B t) (siteWindow y (K*S.W t)) (X ω)} ≤ δ := by
  obtain ⟨q,l,C,k,hq,hC,hk,h⟩ := hc (1/8) (by constructor <;> norm_num)
  obtain ⟨_,_,_,_,_,_,hshape⟩ := hs
  have hz := (hshape q l hq).2.1
  have htend : Tendsto (fun z : ℝ => C * Real.exp (-z)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  obtain ⟨z,hz₁,hz₂⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (htend.eventually (gt_mem_nhds hδ))).exists
  refine ⟨exitError S K C z k, exit_error_pos hS hK hz₁ hC, ?_⟩
  filter_upwards [eventually_ge_atTop S.t₀] with T hT a y Ω _ P _ X hw
  have ht := hS.t₀_ge.trans hT
  have ht' := zero_lt_one.trans_le ht
  refine le_trans (hw.use_slab paths (h 1 T y z ht hz₁) (a+T+1) ?_) hz₂.le
  intro n ω _ hn hl p hp hi
  have hb : time (after (a+T)) < a+T+1 := lt_add_one _
  have hp' := hn.pull hb hp
  obtain ⟨hi',he⟩ := panel_inside (unit_panel a ht')
  have ht'' : time (slide (-(a+T+1)) (before a)) <
      time (slide (-(a+T+1)) (after (a+T))) := sub_pos.mp (he.symm ▸ ht')
  have hv := (hl _ _ hi' ht'' p.start p.finish).1 _ hp' rfl (carry_finish _ _)
  rw [he,carry_cost] at hv
  have hE := exit_allowance hS hK hz₁ hC hk hT le_rfl
    ((min_le_left |(p.start:ℝ)-y| |(p.finish:ℝ)-y|).trans hi)
  have h₀ := (hz T ((p.finish:ℝ)-p.start) ht'.le).2
  exact le_trans (by linarith only [hE,h₀]) hv

end TetrominoDeposition.Shells.Interior.BarBand
