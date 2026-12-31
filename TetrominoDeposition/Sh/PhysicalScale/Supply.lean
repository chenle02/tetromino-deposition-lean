/-
Le Chen. T:sh-order, II. Combine the two variance inputs with Q11. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Statistics

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical Cell

universe u

/-- V2 fixes the root. V3 applies its estimates to every positive root
of the same speed, so the two sets of constants can be used together. -/
lemma supply (v1 : AnchorSpatialMoments.{u}) (v2 : AnchorInverseScale.{u})
    (g : ℝ → ℝ) (hs : FlatComparison.Speed.{u} g) :
    ∃ B, Data.{u} g B := by
  have v3 := anchorDurations_of anchorSpeeds v1 v2
  obtain ⟨Ω,_,P,_,N,_,hN⟩ := bits_exist.{u} 1
  have hn := hN.1
  obtain ⟨g₀,B,hB,C,c,t₀,hC,hc,_,_,_,_,_,_,_,hv⟩ := v2
  have he : g₀ = g := (hv Ω P N hn).1.symm.trans (hs Ω P N hn)
  subst g₀
  obtain ⟨g₁,_,h₁,_,_,⟨a,l,K,t₁,ha,hl,_,ht₁,hL⟩,_⟩ := v3
  have he : g₁ = g := (h₁ Ω P N hn).1.symm.trans (hs Ω P N hn)
  subst g₁
  obtain ⟨_,_,D,_,_,_,hD,hflat,_⟩ := v1.1
  have hr : Duration.Root g B := fun t ht => ⟨(hB.1 t ht).1,(hB.1 t ht).2.1⟩
  obtain ⟨hpow,hheight⟩ := hL B hr
  have hw := windows (g := g) (B := B) (t₀ := t₀) hC hc
    (fun X _ μ _ A hA => (hv X μ A hA).2.1)
  obtain ⟨_,_,_,hconv,hpos⟩ := speedFacts hn
  rw [hs Ω P N hn] at hconv hpos
  exact ⟨B,properties hB,hconv,hpos,hs,
    ⟨a,l,t₁,ha,hl,ht₁,fun s t hst ht => (hpow s t hst ht).1⟩,hw,spatial hD hflat,
    statistics hs (properties hB) hw hl ht₁ hheight⟩

end TetrominoDeposition.Sh.PhysicalScale
