/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. Joint tests for the unchanged and refilled arrays
at each radius. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofCrop
public import TetrominoDeposition.Sh.UprightRefillProofBandMoment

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

def both (U : Variables.Readers) (Q : ℕ → Box) (s : ℝ) (k : ℤ) : Variables.Readers :=
  fun D I j x => max (U D I j x)
    (U D I j (bandSwap I (Films.lo (Q j) s) (Films.hi (Q j) s) (Films.sites (Q j) k) x))

lemma test_both (I : Band) (j : ℕ) :
    test (both U Q s k) ρ Z D I j =
      test U ρ Z D I j ∩ Films.exchange (Q j) s k ⁻¹' test U ρ Z D I j := by
  ext x
  simp only [test,value,both,mem_ofPred_eq,mem_inter_iff,mem_preimage,Films.exchange,
    crop_swap,max_le_iff]

lemma good_both (j : ℕ) {x : Copies} :
    x ∈ Variables.good (both U Q s k) ρ Z D j ↔
      x ∈ Variables.good U ρ Z D j ∧
      Films.exchange (Q j) s k x ∈ Variables.good U ρ Z D j := by
  simp only [Variables.good,mem_ofPred_eq,test_both,mem_inter_iff,mem_preimage,forall_and]

lemma tests_both (hl : LocalTests B M U) (hb : iIndepFun readBand M) :
    Tests M (both U Q s k) := by
  have h (D : ℝ) (hD : 1 ≤ D) (I : Band) (j : ℕ) : Measurable (both U Q s k D I j) :=
    (hl.measurable D hD I j).sup ((hl.measurable D hD I j).comp (Selected.patchChain_meas _))
  refine ⟨fun D hD I j => (h D hD I j).comp (band_meas I),fun D hD => ?_⟩
  exact hb.comp (fun I x j => both U Q s k D I j x)
    (fun I => Measurable.of_eval (h D hD I))

/-- For each j the complementary array is independent of the filled one. There is
no requirement that the changes of law agree at different j. -/
lemma marginal_both [IsProbabilityMeasure M] (hl : LocalTests B M U) {C c : ℝ}
    (ht : ∀ D, 1 ≤ D → ∀ I y, 1 ≤ y →
      M.real {z | ∃ j, y < value U D I j z} ≤ C * Real.exp (-c*y))
    (hs : ∀ j, MeasurePreserving (Films.exchange (Q j) s k) M M) :
    Marginal M (both U Q s k) (2*C) c := by
  intro D hD I j θ Z ha
  have hm := (hl.split D hD θ Z 1 j).1 I
  have hh := failure_tail ht hD I j ha
  rw [test_both,compl_inter,← preimage_compl]
  refine (measureReal_union_le _ _).trans ?_
  rw [(hs j).measureReal_preimage hm.compl.nullMeasurableSet]
  linarith

lemma Tests.good_meas (hl : Tests M U) (hD : 1 ≤ D) (j : ℕ) :
    MeasurableSet (Variables.good U ρ Z D j) := by
  simp only [Variables.good,ofPred_forall]
  exact MeasurableSet.iInter (fun I => hl.test_meas D hD I j)

end TetrominoDeposition.Sh.Upright.Refill.BandLaw
