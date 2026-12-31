/-
Le Chen. II, Chapter 20. Scale and fluctuation estimates for square clocks. Adapted from
Sh.UprightRatiosProofData, Windows, Statistics and Spatial.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Travel
public import TetrominoDeposition.Sh.AnchorShape
public import TetrominoDeposition.Sh.AnchorDurationsClosure
public import TetrominoDeposition.Cell.PhysicalConfinement.DriftStats
public import TetrominoDeposition.Cell.SpatialOscillationTarget
public import TetrominoDeposition.Cell.FixedTailsTilt
public import TetrominoDeposition.Cell.ScoreMGF
public import TetrominoDeposition.Shells.Variables.SpeedRatioClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical Cell Endgame

universe u

lemma one_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one,le_rfl⟩

def tests (n : Counts) (v b u : ℝ) (t : Time) (z : ℝ) : Prop :=
  sqPenWinPred n M v b u 0 t z ∧
    (t:ℝ)*v - score 1 n Sh.full 0 (initialWindow t) .output 0 ≤ u*b

def WindowTail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Counts) (v : ℝ) (B : ℝ → ℝ) (t₀ C c : ℝ) : Prop :=
  ∀ t : Time, t₀ ≤ (t:ℝ) → ∀ z u : ℝ, 1 ≤ u →
    P.real {ω | ¬ tests (N ω) v (B t) u t z} ≤ C * Real.exp (-(c*u))

def Windows (v B : ℝ → ℝ) : Prop :=
  ∃ t₀ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → WindowTail P N (v 0) B t₀ C c

def Spatial : Prop :=
  ∃ K : ℕ → ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N → ∀ t : Time, 1 ≤ (t:ℝ) →
      Cell.SpatialMoments P (fun ω i => anchorScore N t 0 i ω) K

open Cell.PhysicalConfinement (FlatStats)

def flatOrigin {Ω : Type*} (N : Ω → Counts) (t : Time) (v b : ℝ) (ω : Ω) : ℝ :=
  (anchorScore N t 0 0 ω - (t:ℝ)*v) / b

def Statistics (v B : ℝ → ℝ) : Prop :=
  ∃ d L t₀ : ℝ, 0 < d ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, t₀ ≤ (t:ℝ) →
        FlatStats P (flatOrigin N t (v 0) (B t)) d L

structure Data (v B : ℝ → ℝ) : Prop where
  scale : Cell.PhysicalScaleProps v B
  convex : ConvexOn ℝ univ v
  nonneg : 0 ≤ v 0
  speed : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → anchorSpeed P N = v
  lower : ∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ 1 ≤ t₀ ∧
    ∀ s t, t₀ ≤ s → s ≤ t → c * (t/s)^a ≤ B t / B s
  tail : Windows.{u} v B
  spatial : Spatial.{u}
  stats : Statistics.{u} v B

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma prices_restart {n : Counts} {b : Marks} (hg : good n) (w t : Time) (x y q : ℤ) :
    q ∈ prices (resumeAt w (n,b)).1 (resumeAt w (n,b)).2 0 t x y ↔
      q ∈ prices n b w (w+t) x y := by
  simp only [prices,Set.mem_ofPred_eq,word_restart hg.1,add_zero]

open Cell (resumeAt markedRestart)

lemma record_resume (hn : Clocks P N) (a : Time) :
    IdentDistrib (fun ω => resumeAt a (N ω, M)) (fun ω => (N ω, M)) P P :=
  ((markedRestart.{u}).2 (Measure.dirac (cell true)) Ω P N (fun _ => M) (Anchor.plain_inputs hn (cell true)) a).2.comp measurable_fst

lemma record_indep (hn : Clocks P N) (a : Time) :
    IndepFun (fun ω => stopped (N ω) M a) (fun ω => resumeAt a (N ω, M)) P :=
  ((markedRestart.{u}).2 (Measure.dirac (cell true)) Ω P N (fun _ => M) (Anchor.plain_inputs hn (cell true)) a).1.comp
    measurable_fst measurable_fst

end TetrominoDeposition.Sh.PhysicalScale
