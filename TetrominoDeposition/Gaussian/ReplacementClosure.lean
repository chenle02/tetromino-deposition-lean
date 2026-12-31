/-
Le Chen. Conditional comparison of maxima with the pinned Gaussian walk. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
When replacing increments by Gaussian ones, we follow the draft KPZ scaling for ballistic deposition
directed by James Stephens, which credits the idea of comparing priced choices to A conditional mean
test for the directed landscape, a manuscript of the FPP-fluctuations project.
-/
module

public import TetrominoDeposition.Gaussian.OfferComparison
public import TetrominoDeposition.Gaussian.PowerLoss
public import TetrominoDeposition.Gaussian.ReplacementData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

/-- Conditional on the profile estimates, Mixed, StepVariance and
Squares. The walk and all offers are quantified after the constants. -/
theorem conditionalReplacement : ConditionalReplacement := by
  intro μ _ δ D hδ hd hp hmix hv hsq
  let β := δ/8
  have hb : 0 < β := by unfold β; positivity
  have hu : β < min (δ/4) (1/4) := by
    unfold β
    exact lt_min (by linarith only [hδ]) (by linarith only [hd])
  obtain ⟨p,hp',hm⟩ := replacement_moment hb
  obtain ⟨C,N,hc,hn,h⟩ := replacement_data hδ hd hv.1 hp hmix hsq hb hu
  obtain ⟨A,ha,he⟩ := offer_comparison hp D hc hp'
  obtain ⟨B,hB,hpow⟩ := replacement_power hb ha
  refine ⟨β/600,B,N,by positivity,hB,hn,?_⟩
  intro ν _ hw n hn' I hI hi f
  obtain ⟨d,hd,hdn,ht,ht1,hr,hcut⟩ := h n hn'
  have h₁ := hn.trans hn'
  exact ⟨offered_integrable hI f (fun i => (hp.2.1 i).1),
    offered_integrable hI f (fun i => (walk_mean hw i).1),
    (he ν hw hd hdn ht ht1 hr (hm n h₁) hcut I hI hi f).trans (hpow n h₁)⟩

end TetrominoDeposition.Gaussian
