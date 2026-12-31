/-
Le Chen. T:sh-order, I13e–g. D2. D2 at all sufficiently large panel counts and then all
large raw scales. Book, Chapter 20. Adapts Sh.AnchorCrossings.PanelOrder.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Tracking
public import TetrominoDeposition.Sh.UprightCrossings.Sizing

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells Shells.CuttingPlanarity
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree More Allowed)

open Variables (Scales)
open Filter
/-- The tracking clause of PanelsAt. Neither the initial clock law nor
the success probability enters this part. -/
theorem panelOrder {S : Scales} {g : ℝ → ℝ} {d D δ c C A : ℝ}
    (hS : S.Physical g) (hd : 0 < d) (hd' : d ≤ 1) (hD : 2 ≤ D) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hC : 5 ≤ C) (hA : 1 ≤ A) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      ∃ r₀ : ℝ, S.t₀ ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
        S.t₀ ≤ d*r/K ∧ ∀ (a : ℝ) (z : ℤ) (v : ℝ) (b : Budget),
        b.L = C*Real.log (2*K:ℝ)^C → b.H false ≤ b.R₁ → b.H true ≤ b.R₂ →
          (Panels.mk ⟨S,v,r,d,D,a,z⟩ K b A).track c C δ := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (Panels.fit_scale hS hd hd' hD hδ hc hC hA)
  refine ⟨k,(hk k le_rfl).1,?_⟩
  intro K hK
  obtain ⟨r₁,hr₁⟩ := eventually_atTop.1 (hk K hK).2
  refine ⟨max S.t₀ r₁,le_max_left _ _,?_⟩
  intro r hr
  obtain ⟨hs,ht⟩ := hr₁ r ((le_max_right _ _).trans hr)
  exact ⟨hs,fun a z v b hl hm hn => (ht a z v b hl hm hn).track⟩

end TetrominoDeposition.Sh.Upright.Crossing
