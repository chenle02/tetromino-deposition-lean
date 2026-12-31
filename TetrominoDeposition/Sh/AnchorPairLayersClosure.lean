/-
Le Chen. Square V.3 Chapter 20. Supply the simultaneous all-layer estimate with one price for
a pair.
-/
module

public import TetrominoDeposition.Sh.PanelLayers.Cost
public import TetrominoDeposition.Sh.PanelLayers.Link
public import TetrominoDeposition.Sh.PanelLayers.Mesh
public import TetrominoDeposition.Sh.PanelLayers.Uniform

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace TetrominoDeposition.Sh

open Graphical Shells PanelLayers
open Diameter (loss loss_ge eta power_pos mesh_ready pick_d)

universe u

/-- The threshold for the ratio is chosen using one clock law only.
The count reader transfers this choice to every realization. -/
theorem anchorPairLayers_of (slabs : AnchorSlabCosts.{u}) (fixed : Ramp.FixedCut.{u}) :
    AnchorPairLayers.{u} := by
  intro g S hg hs
  obtain ⟨Ω,ms,P,mp,N,B,hn⟩ := Cell.bits_exist.{u} 1
  have hN : Clocks P N := hn.1
  apply uniform_layers hN
  intro K hK ρ δ hρ hδ
  obtain ⟨d,hd⟩ := pick_d hs
  have hl : 1 ≤ loss 1 := loss_ge le_rfl
  have hu := ordinary slabs hg hs K (eta S d) (loss 1) hK (power_pos hs hd).2.2.2.1 hl
  obtain ⟨C,s₀,hC,h₀,hfix⟩ := fixed g S hg hs d 1 K hd le_rfl hK Ω P N hN
  refine PanelLayers.scale hs hd h₀ (by positivity : 0 < 1+4*(1+C)) hρ hδ ?_
  filter_upwards [hu,hfix,mesh_ready hs hd] with M hbad hcut hm
  intro s hs₀ hM a ha m l hf r
  have ht := h₀.trans hs₀
  have hb : (P.prod P).real {ω | Failure S (g 0) K a s M d N ω} ≤ M^(-loss 1) := by
    simpa only [Failure,Int.cast_zero] using hbad s ht hM a 0 Ω P N hN
  refine mesh (v := g 0) hs hd (by linarith : 1 ≤ 1+C) hm ht N ?_ ?_
  · have h' := hb.trans (Real.rpow_le_rpow_of_exponent_le hm.base (neg_le_neg hl))
    refine sample_bound ?_ h'
    rintro ω ⟨p,hp,hfail⟩
    exact bad_pair ha hf hp hfail
  · intro c hc hc'
    have h := hcut s hs₀ a c hc hc' m (.pairs l) hf r (per_list ha hf hb)
    exact (to_spot ha c h).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg (zero_le_one.trans hm.base) _))

end TetrominoDeposition.Sh
