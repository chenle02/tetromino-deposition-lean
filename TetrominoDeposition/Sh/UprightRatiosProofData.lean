/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Gather the physical
estimates and the restart law for a constant mark.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofStatistics
public import TetrominoDeposition.Cell.PhysicalModulusClosure
public import TetrominoDeposition.Cell.PhysicalStrictDrop.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

universe u

/-- Physical units for the modulus, excess, strip and record estimates.
The statements are simultaneous in the clock space. -/
structure Data (v B : ℝ → ℝ) : Prop where
  scale : Cell.PhysicalScaleProps v B
  convex : ConvexOn ℝ univ v
  nonneg : 0 ≤ v 0
  speed : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → Cell.velocity P N (fun _ => M) = v
  lower : ∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ 1 ≤ t₀ ∧
    ∀ s t, t₀ ≤ s → s ≤ t → c * (t/s)^a ≤ B t / B s
  tail : Windows.{u} v B
  spatial : Spatial.{u}
  stats : Statistics.{u} v B

lemma supply {g B : ℝ → ℝ} (hs : Speed.{u} g) (hf : FlatMoments.{u})
    (hB : Cell.PhysicalScaleProps g B) (ht : FixedTails.{u} (g 0) B)
    (hp : Preliminary.{u} B) : Data.{u} (velocity g) (width B) := by
  have hw := windows hB ht
  exact ⟨units hB,convex hs,by rw [velocity_zero]; exact mul_nonneg (by norm_num) hs.2.2.1,
    fun _ _ _ _ _ h => velocity_eq hs h,width_lower hp,hw,spatial hf,statistics hB hs hp hw⟩

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma bar_inputs (hn : Clocks P N) :
    Inputs (Measure.dirac bar) P N (fun _ => M) :=
  physicalInputs Ω P N hn bar (.inr rfl)

open Cell (resumeAt markedRestart)

lemma record_resume (hn : Clocks P N) (a : Time) :
    IdentDistrib (fun ω => resumeAt a (N ω, M)) (fun ω => (N ω, M)) P P :=
  ((markedRestart.{u}).2 (Measure.dirac bar) Ω P N _ (bar_inputs hn) a).2.comp measurable_fst

lemma record_indep (hn : Clocks P N) (a : Time) :
    IndepFun (fun ω => stopped (N ω) M a) (fun ω => resumeAt a (N ω, M)) P :=
  ((markedRestart.{u}).2 (Measure.dirac bar) Ω P N _ (bar_inputs hn) a).1.comp
    measurable_fst measurable_fst

end TetrominoDeposition.Sh.Upright.Ratios
