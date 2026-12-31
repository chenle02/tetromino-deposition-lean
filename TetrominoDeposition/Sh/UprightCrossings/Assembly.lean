/-
Le Chen. T:sh-order, I13e–g. Choose budgets and the saving before the probability space.
Book, Chapter 20. Adapts the budget argument of Sh.AnchorCrossings.FromInputs.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Schedule
public import TetrominoDeposition.Sh.UprightCrossings.Translate.Uniform
public import TetrominoDeposition.Sh.UprightAddition.BarModel
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Crossing

open Shells
open Cell (AxisZ Tag)
open Shells.Variables (Scales)
open Shells.Diameter (Region)
open Shells.Lines (Clock Datum Adds Agree Change Coupled Allowed)

open Graphical Addition

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts}

lemma under (h : Clocks P N) {p : Measure AxisZ → Prop} (hp : p (pairLaw P N)) :
    UnderClocks.{u} p := by
  intro Λ _ Q _ M hm
  change p (pairLaw Q M)
  rwa [pairLaw_eq hm h]

namespace Panels

variable {S : Scales} {g : ℝ → ℝ} {read : Insertion.Reader}
    {d D δ H e η c L M J : ℝ}

/-- Use the common law to choose the panel sizes, and translate the
single fixed-origin construction only after the saving has been set. -/
theorem assemble (hN : Clocks P N) (hrd : Insertion.Extraction read)
    (phys : S.Physical g) (param : Parameters d D δ H e η)
    (hc : 0 < c) (hM : 5 ≤ M) (unit : UnitGain.{u} S (g 0) L) (hJ : 1 ≤ J)
    (h : ∀ᶠ K : ℕ in atTop, Schedule (pairLaw P N) S (g 0) d D δ H e η c M L J K) :
    PanelsAt.{u} S (g 0) d D δ η ∧ Prescribed.{u} read S (g 0) d D δ H e η := by
  have hL := unit.1.le
  obtain ⟨K₀,hK⟩ := eventually_atTop.1 h
  constructor
  · refine ⟨M,c,L,J,K₀,by linarith,hc,unit,hJ,(hK _ le_rfl).1,?_⟩
    intro K hk
    obtain ⟨_,b,h₁,hl,hm,hn,hb,r₀,hr,ht⟩ := hK K hk
    refine ⟨b,h₁,hl,hm,hn,hb,r₀,hr,?_⟩
    intro r hr a z
    obtain ⟨hs,hsub,htest,htrack,_⟩ := ht r hr a z
    exact ⟨hs,hsub,under hN htest,htrack⟩
  · obtain ⟨hd,hD,hδ,hH,he,_⟩ := param
    have hd₀ : 0 < d := by rcases hd with rfl|rfl <;> norm_num
    have hd₁ : d ≤ 1 := by rcases hd with rfl|rfl <;> norm_num
    obtain ⟨K₁,_,hw⟩ := collectionOrder phys hd₀ hd₁ hD hδ
      (by linarith : D+1 < H+1) (show e/2 ∈ Ioo 0 (δ/20) from
        ⟨by linarith [he.1],by linarith [he.1,he.2]⟩) hc hM hL hJ
    let K := max K₀ K₁
    obtain ⟨_,b,_,hl,hm,hn,hb,r₀,hr,ht⟩ := hK K (le_max_left _ _)
    obtain ⟨r₁,_,hs⟩ := hw K (le_max_right _ _)
    let Z := max (priceCap d D K b M) (max (2*listBound d D K:ℝ) (4*b.R₁*K))
    refine ⟨Z,max r₀ r₁,(cap_one d D K b M).trans (le_max_left _ _),
      hr.trans (le_max_left _ _),?_⟩
    intro r h
    obtain ⟨σ,hσ,hσ',hv⟩ := hs b hl hm hn hb r ((le_max_right _ _).trans h)
    refine ⟨σ,by linarith,hσ'.trans ((le_max_right _ _).trans (le_max_right _ _)),?_⟩
    obtain ⟨_,hcount,win⟩ := hv 0 0 (g 0)
    have hraw := (le_max_left _ _).trans h
    obtain ⟨_,_,_,_,hker⟩ := ht r hraw 0 0
    have hp := hker σ Z win (le_max_left _ _)
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcount) (by norm_num : (0:ℝ) ≤ 2)).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
    have hr₀ : 0 < r := zero_lt_one.trans_le (phys.t₀_ge.trans (hr.trans hraw))
    obtain ⟨m⟩ := Strip.motion hN
    apply under hN
    exact Strip.uniform (q := ⟨S,g 0,r,d,D,0,0⟩) m (clock_supply hN).2.2 hrd
      (mul_pos hd₀ hr₀) hp

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
