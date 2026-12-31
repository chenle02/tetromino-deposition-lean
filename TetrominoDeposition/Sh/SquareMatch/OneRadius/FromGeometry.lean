/- Le Chen. The measurable event from the deterministic comparison. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Data

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Graphical Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

lemma side_values (X : Clock × Clock) (k : Bool) : side k (values X) = (side k X).1 := by
  cases k <;> rfl

theorem matching_of {g : ℝ → ℝ} {S : Scales} {M : Swap.Space}
    (hS : S.Physical g) (hM : M.Law) (hE : Eight M S (g 0)) (hJ : Geometry S (g 0)) :
    Matching M S (g 0) := by
  have := hM.1
  have : IsProbabilityMeasure M.fresh := by unfold Swap.Space.fresh; infer_instance
  intro E
  obtain ⟨Dc,D₀,D₁,hDc,hD₀,hD₁,hDD,H1⟩ := hJ E
  refine ⟨D₀,D₁,hD₀,hD₁,fun D hD ξ hξ hξ1 => ?_⟩
  obtain ⟨w,hw,H2⟩ := H1 D hD ξ hξ hξ1
  refine ⟨w,hw,fun ξ' hξ' hξξ => ?_⟩
  obtain ⟨Φ,h₀,hΦ,hh₀,H3⟩ := H2 ξ' hξ' hξξ
  refine ⟨Φ,h₀,hΦ,hh₀,fun h hh hhh => ?_⟩
  obtain ⟨τ,hτ,ho,δ,Hc,e,hδ,hδ1,hHc,he,heδ,r₁,H4⟩ := H3 h hh hhh
  refine ⟨τ,hτ,ho,fun η hη => ?_⟩
  obtain ⟨q,C,r₀,hq,hC,hr₀,H5⟩ := hE Dc D δ Hc e η hDc (hDD.trans_le hD)
    hδ hδ1 hHc he heδ hη.1 hη.2
  refine ⟨min q 1,C,max r₀ r₁,⟨lt_min hq one_pos,min_le_right _ _⟩,hC,
    hr₀.trans (le_max_left _ _),fun r hr => ?_⟩
  have hrt := hr₀.trans ((le_max_left _ _).trans hr)
  have hr0 := hS.t₀_pos.trans_le hrt
  obtain ⟨σ,hσ,A,mA,ρ,pρ,pts,c,hc,ht,hs,hd,G,hG,hG1,hGs,H7⟩ := H5 r ((le_max_left _ _).trans hr)
  refine ⟨∑ i, σ i,A,mA,ρ,pρ,pts,c,hc,ht,hd,G,hG,?_,hGs,?_⟩
  · rw [probReal_compl_eq_one_sub hG]
    linarith
  filter_upwards [H7] with X hX hXG L R d m o s hL hLτ hready hA
  have reg (Y : Clock × Clock) (k : Bool) : RegularAxis (side k (values Y)) := by
    rw [side_values]
    exact (side k Y).2
  obtain ⟨l,hl,H8⟩ := H4 r ((le_max_right _ _).trans hr) hrt σ hσ (values X) L R d m o hL hLτ
    (fun k => by rw [side_values]; exact hready k) hA
  obtain ⟨H,hH,hHq,H9⟩ := hX hXG l hl
  refine ⟨H,hH,(ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hHq,fun a ha f hf => ?_⟩
  refine H8 (values (c X a)) f (pts X a) ⟨reg _,fun k => (hc.inside X a k).1,hs X a,
    fun k q hq => ((hc.inside X a k).2 q hq).2.2,fun k t z => ?_⟩ (ht X a) hf ?_
  · rw [side_values,side_values]
    exact hc.adds X a k t z
  exact lined_fill hr0 ⟨hh,by linarith [hh₀.2]⟩ (reg _) hf (H9 a ha)

/-- The residual obligation is deterministic and has no clock law or change kernel. -/
theorem one_of (h : ∀ (g : ℝ → ℝ) (S : Scales), S.Physical g → Geometry S (g 0)) :
    OneRadius.{u} := by
  intro hD3 g S hg hs M hm
  exact matching_of hs hm (eight hD3 hg hs hm) (h g S hs)

end TetrominoDeposition.Sh.SquareMatch.Join
