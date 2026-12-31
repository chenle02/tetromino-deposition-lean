/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.SplitClock

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

open Shells.CuttingPlanarity

namespace LocalPrice

variable {Q : Box} {n : Counts} {J : Bool} {a b : Layer} {x y : ℤ}
  {p q : History} {v h : ℝ}

variable {S : Scales} {K ρ δ : ℝ}

/-- Uniform in a fixed exterior. No measurable choice of the list
as a function of the exterior is needed in this section bound. -/
theorem wide_section (hl : AnchorPanel.PairLayers.{u} S) (hk : 1 ≤ K)
    (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ l : ℝ in atTop, ∀ t : ℝ, t+l ≤ 0 →
    ∀ Q : Box, (Q.D-1)*Q.W ≤ K*S.W l → ∀ (J : Bool) (m : Counts),
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      ∃ E : Set Ω, MeasurableSet E ∧ P E ≤ ENNReal.ofReal δ ∧
        ∀ ω ∉ E, ∀ n, Splice n m (N ω) t (t+l) →
          ∀ p q, competitive Q n J (before t) (after (t+l)) ((M:ℝ)^(-(1:ℝ)/2)*S.B l) p →
            competitive Q n J (before t) (after (t+l)) ((M:ℝ)^(-(1:ℝ)/2)*S.B l) q →
            p.Close q none (ρ*S.W l) := by
  filter_upwards [hl K hk ρ δ hρ hδ] with M hM
  filter_upwards [hM,eventually_ge_atTop (0:ℝ)] with l hu hl'
  intro t ht Q hQ J m Ω _ P _ N hN
  obtain ⟨k,e,r,he,hr⟩ := price_list Q m J (before t) (after (t+l))
  obtain ⟨F,hF,hread,hp⟩ := hu t ht Q.b.2 k e (fun i =>
    ⟨le_trans (he i).1 hQ,le_trans (he i).2 hQ⟩)
  let E := {ω | (r,N ω) ∈ F}
  have hm : MeasurableSet E := (measurable_const.prodMk hN.1) hF
  have hprob : P E ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
    exact ENNReal.ofReal_le_ofReal ((hp Ω P N hN).1 r)
  refine ⟨E,hm,hprob,?_⟩
  intro ω hω n hs p q h₁ h₂ c hc hc'
  rw [← hs.price_eq (Q := Q) (J := J) (by linarith)] at hr
  by_contra! hw
  exact hω ((hread _ hs.2.2.1 r).mpr
    ⟨p,q,c,(near_iff hr (fun _ => hs.middle ht)).mp h₁,
      (near_iff hr (fun _ => hs.middle ht)).mp h₂,hc,hc',hw⟩)

end LocalPrice

end TetrominoDeposition.Sh.AnchorCylinder
