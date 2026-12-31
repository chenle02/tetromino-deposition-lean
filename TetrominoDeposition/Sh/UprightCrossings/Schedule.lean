/-
Le Chen. T:sh-order, I13e–g. D1. Budgets fixed before the raw scale, origin, field and
selected lines. Book, Chapter 20. Adapts Sh.AnchorCrossings.Schedule.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Kernel
public import TetrominoDeposition.Sh.UprightCrossings.AnalyticBudget
public import TetrominoDeposition.Sh.UprightCrossings.PanelOrder

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree Allowed)

open Variables (Scales)
open Diameter (Region)
open Filter
open scoped ENNReal

namespace Panels

variable {μ : Measure AxisZ} [IsProbabilityMeasure μ] {S : Scales} {g : ℝ → ℝ}
    {Φ : ℝ → ℝ → ℝ} {q C d D δ H e η c A L M : ℝ} {k : ℕ}
    {V : Type} [MeasurableSpace V] {ν : Measure V} [IsProbabilityMeasure ν]

def Equipped (p : Panels) (μ : Measure AxisZ) (c M δ e H η : ℝ) : Prop :=
  p.S.t₀ ≤ p.s ∧ (∀ j < p.K, ∀ i ∈ p.grid, (p.box j i 1).sites ⊆ p.core.sites) ∧
    p.tests μ c M η ∧ p.track c M δ ∧
    ∀ σ Z : ℝ, p.Wins c δ e H σ → p.prices M ≤ Z →
      2*p.choices.card ≤ Z → p.basic μ δ e H η σ Z

def Schedule (μ : Measure AxisZ) (S : Scales) (v d D δ H e η c M L J : ℝ) (K : ℕ) : Prop :=
  1 ≤ K ∧ ∃ b : Budget, 1 ≤ b.L ∧ b.L = M*Real.log (2*K:ℝ)^M ∧
    b.H false ≤ b.R₁ ∧ b.H true ≤ b.R₂ ∧ b.R₂ ≤ J*(1+Real.log (2*K:ℝ))^J ∧
    ∃ r₀ : ℝ, S.t₀ ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r → ∀ (a : ℝ) (z : ℤ),
      (Panels.mk ⟨S,v,r,d,D,a,z⟩ K b L).Equipped μ c M δ e H η

lemma schedule (an : Analytic S g Φ q C k) (law : SlabLaw μ S (g 0) Φ q C k)
    (hq : Quiet μ) (hb : Levels μ S (g 0) A L) (hL : 1 ≤ L)
    (hc : Conditioning μ ν) (param : Parameters d D δ H e η) :
    ∃ M J : ℝ, 5 ≤ M ∧ 1 ≤ J ∧
      ∀ᶠ K : ℕ in atTop, Schedule μ S (g 0) d D δ H e η an.c M L J K := by
  obtain ⟨hd,hD,hδ,_,he,hη⟩ := param
  have hd₀ : 0 < d := by rcases hd with rfl|rfl <;> norm_num
  have hd₁ : d ≤ 1 := by rcases hd with rfl|rfl <;> norm_num
  let u := Lines.load (loadFactor D d C η)
  have ht := (load_pos hD hd₀ an.hC hη.1).le
  have hu : ∀ j, 1 ≤ u j := Lines.load_one ht
  have hul : Lines.LogBound u := Lines.load_log ht
  obtain ⟨M,hM,ha,hbound⟩ := choose_log (an.required_log hD hL hu hul) A
  obtain ⟨J,hJ,hbgt⟩ := an.budgets hL (by linarith : 1 ≤ M) hu hul
  refine ⟨M,J,hM,hJ,?_⟩
  filter_upwards [hbound,fit_scale an.phys hd₀ hd₁ hD hδ an.c_pos hM hL,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1)] with K hk hfit hx
  obtain ⟨b,hl,hm,hn,hb',hR⟩ := hbgt K hfit.1
  have h₁ : 1 ≤ b.L := le_trans (by linarith) (log_budget hM hL hD hx hl).1
  have h₂ : ∀ i, 1 ≤ b.H i := by
    have h₃ : 1 ≤ b.H false := by simp only [Budget.H, Bool.false_eq_true, ite_false]; nlinarith
    rintro (_|_)
    · exact h₃
    · change 1 ≤ 20*b.R₁
      linarith [h₃.trans hm]
  refine ⟨hfit.1,b,h₁,hl,hm,hn,hb',?_⟩
  have hs : Tendsto (fun r : ℝ => d*r/K) atTop atTop :=
    (tendsto_id.const_mul_atTop hd₀).atTop_div_const (Nat.cast_pos.mpr hfit.1)
  have hraw : ∀ᶠ r : ℝ in atTop, S.t₀ ≤ r ∧ ∀ (a : ℝ) (z : ℤ),
      (Panels.mk ⟨S,g 0,r,d,D,a,z⟩ K b L).Equipped μ an.c M δ e H η := by
    filter_upwards [eventually_ge_atTop S.t₀,hfit.2,hs.eventually (an.ready hD hL (hu K)),
      hs.eventually (hb _ (h₂ false)),hs.eventually (hb _ (h₂ true))]
      with r hr hf hready hfalse htrue
    refine ⟨hr,?_⟩
    intro a z
    let p := Panels.mk ⟨S,g 0,r,d,D,a,z⟩ K b L
    have fit : p.Fit an.c M δ := hf.2 a z (g 0) b hl hm hn
    let test : p.Ready μ g Φ q C k δ M (u K) :=
      ⟨an,rfl,fit,hd,law,hq,hready,hk.trans_eq hl.symm,hR⟩
    have boxes : p.Boxes μ A := by rintro (_|_); exact hfalse; exact htrue
    let w : p.Trials μ M ν := fun i => Classical.choice (one_box fit ha boxes hc i)
    refine ⟨hf.1,fun j _ _ hi => fit.box_space j hi,test.tests hη.1 rfl w,fit.track,?_⟩
    exact fun _ _ win hz hch => test.kernel hη.1 rfl w he.1 win hz hch
  obtain ⟨r₀,hr⟩ := eventually_atTop.1 hraw
  exact ⟨r₀,(hr _ le_rfl).1,fun r h => (hr r h).2⟩

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
