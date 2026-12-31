/- Le Chen. D1–D3. Closure at the type. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Schedule

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Crossing
open Shells
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree Allowed)
open Refill (cost)

open Variables (Scales)
open Diameter (Region)
open Filter
open scoped ENNReal

namespace Panels

variable {μ : Measure AxisZ} {S : Scales} {g : ℝ → ℝ}
    {d D δ H e η c L M J : ℝ}

theorem assemble (phys : S.Physical g) (param : Parameters d D δ H e η)
    (hc : 0 < c) (hM : 5 ≤ M) (hL : 1 ≤ L) (hJ : 1 ≤ J)
    (h : ∀ᶠ K : ℕ in atTop, Schedule μ S (g 0) d D δ H e η c M L J K) :
    PanelsAt μ S (g 0) d D δ η ∧ Prescribed μ S (g 0) d D δ H e η := by
  obtain ⟨K₀,hK⟩ := eventually_atTop.1 h
  constructor
  · refine ⟨M,c,L,J,K₀,by linarith,hc,hL,hJ,(hK _ le_rfl).1,?_⟩
    intro K hk
    obtain ⟨_,b,h₁,hl,hm,hn,hb,r₀,hr,ht⟩ := hK K hk
    refine ⟨b,h₁,hl,hm,hn,hb,r₀,hr,?_⟩
    intro r hr a z
    obtain ⟨hs,hsub,htest,htrack,_⟩ := ht r hr a z
    exact ⟨hs,hsub,htest,htrack⟩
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
    intro a z
    obtain ⟨_,hcount,win⟩ := hv a z (g 0)
    obtain ⟨_,_,_,_,hker⟩ := ht r ((le_max_left _ _).trans h) a z
    exact hker σ Z win (le_max_left _ _)
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcount) (by norm_num : (0:ℝ) ≤ 2)).trans
        ((le_max_left _ _).trans (le_max_right _ _)))

end Panels

universe u

/-- Conditional D1–D3. The four inputs are exactly the square dual, slab, confined return and
one-box conditioning obligations. -/
theorem fromInputs : Parts.FromInputs.{u} := by
  intro hd hs hr hc g S hv hS Ω _ P _ N hN Q
  let μ := Q.prod Q
  obtain ⟨hμ,hclock,hquiet⟩ := clock_supply hN
  have : IsProbabilityMeasure μ := hμ
  obtain ⟨Φ,q,C,k,hq,hC,hk,law⟩ := hs g S hv hS Ω P N hN
  obtain ⟨hn,hm,F,q',m,hF,hq',hm',hb⟩ := hd g S hv hS Ω P N hN Φ q hq
  let an : Analytic S g Φ q C k := ⟨hS,hC,hk,hn,hm,F,q',m,hF,hq',hm',hb⟩
  have returns : Returns μ S (g 0) := by
    obtain ⟨D,p,t₁,hD,hp,ht,hh⟩ := hr g S hv hS Ω P N hN
    refine ⟨D,p,t₁,hD,hp,ht,?_⟩
    intro t ht a z
    obtain ⟨E,hE,hrest⟩ := hh t ht a z
    refine ⟨E,⟨hE.1,?_⟩,hrest⟩
    intro X hx
    simpa only [Return,Diameter.panel,Endpoints,and_assoc] using hE.2 X hx
  obtain ⟨A,L,_,hL,lev⟩ := levels hclock hS returns
  obtain ⟨V,hV,ν,hν,cond⟩ := hc g S hv hS Ω P N hN
  intro d D δ H e η hp
  obtain ⟨M,J,hM,hJ,h⟩ := Panels.schedule (μ := μ) (ν := ν) an law hquiet lev hL cond hp
  exact Panels.assemble hS hp an.c_pos hM hL hJ h

end TetrominoDeposition.Sh.Crossing
