/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. Uniform exponential bound for arbitrary
placements, including overlap between radii. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofBoth

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.BandLaw

open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Shells.Variables
open Cell (Copies AxisZ RecordZ)
variable {M : Measure Copies} {U : Variables.Readers} {B : ℝ → ℝ}
  {ρ Z D A ε d e n : ℝ}
open Cell.Chord (Film frames flags)
variable {μ : Measure Film} [IsProbabilityMeasure μ] {Q : ℕ → Box} {s : ℝ} {k : ℤ}

def Frequent (μ : Measure Film) (U : Variables.Readers) (θ Z A : ℝ) : Prop :=
  ∀ (Q : ℕ → Box) (s : ℝ) (k : ℤ),
    (∀ j, MeasurableSet (Variables.good (both U Q s k) θ Z 1 j)) ∧
    ∀ d e n ε, let E := excess (both U Q s k) θ Z 1 d e n ε
      MeasurableSet E ∧ ((Films.law μ).prod (Films.law μ)).real E ≤
        Real.exp ((1-A*ε)*(indices d e n).card)

lemma high_frequency (hm : MarkedClocks 1 μ frames flags)
    (hl : LocalTests B ((Films.law μ).prod (Films.law μ)) U)
    (he : Exponential ((Films.law μ).prod (Films.law μ)) U)
    {θ : ℝ} (hθ : 0 < θ) (hA : 0 < A) :
    ∃ Z, 1 ≤ Z ∧ Frequent μ U θ Z A := by
  have := Films.prob hm
  obtain ⟨C,c,hC,hc,ht⟩ := he
  let M := (Films.law μ).prod (Films.law μ)
  obtain ⟨Z,hZ,hb⟩ := excess_bound M (show 0 < 2*C by positivity) hc hθ hA.le
  refine ⟨Z,hZ,fun Q s k => ?_⟩
  have hf : Tests M (both U Q s k) := tests_both hl (bands_independent hm)
  have hd : Marginal M (both U Q s k) (2*C) c :=
    marginal_both hl ht (fun j => swapBox_law hm _ _ _)
  have hg (j : ℕ) := hf.good_meas (ρ := θ) (Z := Z) (D := 1) le_rfl j
  refine ⟨hg,fun d e n ε => ⟨?_,hb _ hf hd _ le_rfl _ le_rfl d e n ε⟩⟩
  let R := indices d e n
  have h : Measurable fun x =>
      (R.filter (fun j => x ∉ Variables.good (both U Q s k) θ Z 1 j)).card := by
    simp only [Finset.card_filter]
    exact Finset.measurable_fun_sum _ fun j _ => Measurable.ite
      (hg j).compl measurable_const measurable_const
  exact measurableSet_lt measurable_const
    ((measurable_of_countable (f := fun m : ℕ => (m : ℝ))).comp h)

end TetrominoDeposition.Sh.Upright.Refill.BandLaw
