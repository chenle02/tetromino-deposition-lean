/-
Le Chen. Changing the measure on each choice by two exponential weights. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.TravelIndex
public import TetrominoDeposition.Ages.TravelExp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u a r k K D w σ t L m A B : ℝ} {i j : ℤ}

def TravelMoment (X : Diagram Ω) (u r σ k t L D w m : ℝ) (I : Ω → ℤ × ℤ) : Prop :=
  let F := fun ω => Real.exp (t*(-σ*(((I ω).1:ℝ)-m)/w-k/8))
  let G := fun ω => Real.exp (k/4*((r*X.speed u-X.travelValue u r (I ω))/D-L))
  Integrable F X.law ∧ (∫ ω, F ω ∂X.law) ≤ 1 ∧
    Integrable G X.law ∧ (∫ ω, G ω ∂X.law) ≤ 1

def TravelSteps (X : Diagram Ω) (u r σ k t L D w m : ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → ∃ I : Ω → ℤ × ℤ, AEMeasurable I X.law ∧
    (∀ i, X.Reads (X.future a) {ω | I ω = i}) ∧
    (∀ᵐ ω ∂X.law, X.HasScore a r u (I ω).1 0 ω (X.travelValue u r (I ω))) ∧
    X.TravelMoment u r σ k t L D w m I

lemma travel_steps (hc : 0 < k) (hK : 0 < K) :
    ∃ t L : ℝ, 0 < t ∧ 0 < L ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
      {u r D w σ : ℝ} {f : Cell.ClockField → ℤ},
      LineInput.{v} → X.KernelInput → 0 ≤ r → 0 < D → 0 < w → |σ| = 1 →
      Measurable f → X.GoodStart k K u r D w (f ∘ X.record r) →
      X.TravelSteps u r σ k t L D w (∫ ω,(f (X.record r ω):ℝ) ∂X.law) := by
  obtain ⟨t,L,ht,hL,he⟩ := travel_exp.{v} hc hK
  refine ⟨t,L,ht,hL,?_⟩
  intro Ω _ X u r D w σ f h hk hr hD hw hσ hf hg a ha
  obtain ⟨I,hi,hs,hh⟩ := travel_index h hk ha hr hf hg
  refine ⟨I,hi,hs,hh.mono fun _ hω => hω.2,?_⟩
  have hl : IdentDistrib (fun ω => (I ω).1) (f ∘ X.record r) X.law X.law :=
    (IdentDistrib.of_ae_eq (measurable_fst.comp_aemeasurable hi)
      (hh.mono fun _ hω => hω.1)).trans (chosen_law hk ha hr hf)
  have hm := (measurable_of_countable (X.travelValue u r)).comp_aemeasurable hi
  refine he hg hl hm hw hD ?_ σ hσ
  intro z hz
  refine le_trans ?_ (chosen_loss hk ha hr hf hg hz)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hh] with ω hω h' h₁
  obtain ⟨q,hq,hq'⟩ := h₁
  rw [← hω.1] at hq
  change z*D < r*X.speed u-X.travelValue u r (I ω) at h'
  linarith only [hq.unique hω.2,hq',h']

end Diagram

end TetrominoDeposition.Ages
