/- Le Chen. Square A4, carry the same tests to all clock models. -/
module

public import TetrominoDeposition.Sh.AnchorTestCount.Weighted
public import TetrominoDeposition.Sh.AnchorTestCount.PartsTarget
public import TetrominoDeposition.Graphical.Inputs
public import TetrominoDeposition.Cell.Products
public import TetrominoDeposition.Cell.Sites
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function TopologicalSpace
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorTestCount

open Graphical Shells Anchor Exchange Cuts Cuts.Parts Cuts.Parts.Supply
open Cuts.Parts.Supply.Packed
open Shells.Variables (Scales)
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {m n : Counts} {J : Set ℤ} {a b : Time} {Q : Refill.Box}

variable {d : Data} {z : Point} {r v K D : ℝ} {S : Scales}

variable {G : Point → Set Counts} {B : ℝ≥0∞} {ξ : ℝ} {p : ℕ}

omit [IsProbabilityMeasure P] in
lemma moment_map {E : Point → Set Counts} {F : Finset Point} {f : Counts → ℝ≥0∞}
    (hn : Measurable N) (he : ∀ z, MeasurableSet (E z)) (hf : Measurable f) :
    Moment (P.withDensity (f ∘ N)) N E F p B ↔
    (∫⁻ x, f x * mass F E x ^ p ∂P.map N) ≤ B * ∫⁻ x, f x ∂P.map N := by
  have hm : Measurable fun x => mass F E x ^ p := (mass_meas F he).pow_const p
  have hw : Measurable fun x => f x * mass F E x ^ p := hf.mul hm
  unfold Moment
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,lintegral_map hw hn,
    lintegral_map hf hn,lintegral_withDensity_eq_lintegral_mul P (hf.comp hn)
      (show Measurable fun x => mass F E (N x) ^ p from hm.comp hn)]
  rfl

lemma transport {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {N' : Ω' → Counts} (hn : Clocks P N) (hn' : Clocks P' N')
    (h : WeightedOrder S d v K r ξ P N p B G) : WeightedOrder S d v K r ξ P' N' p B G := by
  have heq : P.map N = P'.map N' :=
    (Cell.independent_family hn.2.2.1 hn'.2.2.1 (fun _ => hn.1.eval) (fun _ => hn'.1.eval)
      fun i => Cell.site_law hn hn' i i).map_eq
  refine ⟨h.1,?_,?_⟩
  · intro z hz
    let U := (Addition.clip d.T z r (S.W r)) ⁻¹' (G z)ᶜ
    have hu : MeasurableSet U := (h.1 z).compl.preimage (clip_meas _ _ _ _)
    change P'.real (N' ⁻¹' U) ≤ ξ
    rw [measureReal_def,← Measure.map_apply hn'.1 hu,← heq,Measure.map_apply hn.1 hu]
    exact h.2.1 z hz
  intro F hi' hs f hf
  have hm := marked_meas S d v K r h.1
  rw [moment_map hn'.1 hm hf.1,← heq,← moment_map hn.1 hm hf.1]
  exact h.2.2 F hi' hs f hf

lemma commonTests
    (h : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∃ G, WeightedOrder S d v K r ξ P N p B G) :
    ∃ G, (∀ z, MeasurableSet (G z)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → WeightedOrder S d v K r ξ P N p B G := by
  obtain ⟨Ω,m,P,hP,N,_,hn⟩ := inputs_exist.{u} (Measure.dirac (1,true))
  obtain ⟨G,hG⟩ := h Ω P N hn.1
  exact ⟨G,hG.1,fun _ _ _ _ _ hc => transport hn.1 hc hG⟩

end TetrominoDeposition.Sh.AnchorTestCount
