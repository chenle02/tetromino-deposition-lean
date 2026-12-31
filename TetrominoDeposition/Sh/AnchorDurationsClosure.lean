/-
Le Chen. T:sh-order. V3 of P:sh-variance. Book, Chapter 20. E1 supplies only the
speed, integrability, mean bound and evenness. The spatial and inverse-scale hypotheses are V1
and V2.
-/
module

public import TetrominoDeposition.Sh.Duration.Doubling
public import TetrominoDeposition.Sh.Duration.Combine

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace TetrominoDeposition.Sh

open Graphical Duration

universe u

/-- The constants are chosen for one b. The uniqueness clause of V2
transfers all the estimates to every positive root at the same ages. -/
theorem anchorDurations_of (e1 : AnchorSpeedShape.{u}) (v1 : AnchorSpatialMoments.{u})
    (v2 : AnchorInverseScale.{u}) : AnchorDurations.{u} := by
  obtain ⟨g,b,⟨hr,cont,hmon,hb,ha⟩,C,c,t₀,hC,hc,_,_,_,ν,hν,_,hpast,hs⟩ := v2
  obtain ⟨⟨d,_,K,hd,_,_,hK,hflat,hprof,_⟩,_⟩ := v1
  obtain ⟨Ω,_,P,_,N,_,hmarks⟩ := Cell.bits_exist.{u} 1
  have hn := hmarks.1
  obtain ⟨g',he⟩ := e1
  have heq : g' = g := (he Ω P N hn).1.symm.trans (hs Ω P N hn).1
  subst g'
  have hm : MeanBound.{u} (g 0) := by
    intro X _ μ _ M hM t
    obtain ⟨_,hi,hu,_⟩ := he X μ M hM
    exact ⟨hi t 0 0,hu t 0⟩
  obtain ⟨l,D,t₁,hl,hD,ht₁,H⟩ :=
    heights hC hc hd hK hflat hprof hν hpast hm hb
      (fun X _ μ _ M hM => (hs X μ M hM).2)
  obtain ⟨_,_,_,_,heven,_⟩ := he Ω P N hn
  obtain ⟨J,t₂,hJ,ht₂,hdbl⟩ := doubling hn hC hc (hs Ω P N hn).2.1 hK hflat hl H hm hb
    (fun s h => (hr s h).1) hmon
  exact Duration.combine (fun X _ μ _ M hM => (hs X μ M hM).1) heven hr cont hmon hb ha
    hl hD ht₁ H hJ ht₂ hdbl

end TetrominoDeposition.Sh
