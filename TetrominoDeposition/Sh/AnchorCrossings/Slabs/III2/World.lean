/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightSlabCostsProofWorld.lean for
square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Carry
public import TetrominoDeposition.Sh.Anchor.Base
public import TetrominoDeposition.Shells.HistoryJoin.Clocks
public import TetrominoDeposition.Mix.PathSumCount

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Plane

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

open ProbabilityTheory Function

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {X : Ω → AxisZ}

/-- Every deterministic cut gives the marginal one-sided law. No
independence between different cuts is asserted or needed. -/
structure World (P : Measure Ω) (X : Ω → AxisZ) : Prop where
  regular : ∀ᵐ ω ∂P, RegularAxis (X ω)
  atCut : ∀ r : ℝ, ∃ N : Ω → Counts, Clocks P N ∧
    ∀ᵐ ω ∂P, Aligned (N ω) (X ω) r

def two (N : Ω → Counts) : Ω × Ω → AxisZ :=
  let f := Cell.stored N (fun _ => full)
  Prod.map f f

omit [IsProbabilityMeasure P] in
lemma true_flags {B : Ω → Cell.Bits} (hm : MarkedClocks 1 P N B) :
    ∀ᵐ ω ∂P, B ω = full := by
  have hall : ∀ᵐ ω ∂P, ∀ j, B ω j = true := by
    refine ae_all_iff.mpr fun j => ?_
    have hc := hm.2.2.2.2 j
    rw [bernoulliMeasure_one] at hc
    exact hc.ae_eq_of_dirac
  exact hall.mono fun _ hw => funext hw

lemma model (hn : Clocks P N) : World (P.prod P) (two N) := by
  have hm : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hn
  have hreg : ∀ᵐ w ∂P.prod P, RegularAxis (two N w) :=
    (AxisShift.quiet_pair hm 0).mono fun _ hw => hw.1
  refine ⟨hreg, fun r => ?_⟩
  obtain ⟨C, -, hC, hl⟩ := axisShift.{u}
  obtain ⟨h₁,h₂⟩ := HistoryJoin.moved_clocks hm ((hl 1 Ω P N (fun _ => full) hm r 0).1)
    (fun X hX => (hC r 0 X hX).1)
  let Y := fun w => (C r 0 (two N w)).2
  refine ⟨HistoryJoin.count ∘ Y, h₁.1, ?_⟩
  filter_upwards [hreg,h₂,true_flags h₁] with w hw hY hf
  have he : C r 0 (two N w) = PassageAgreement.axis (HistoryJoin.count (Y w))
      full (C r 0 (two N w)).1 := by
    change HistoryJoin.flag (Y w) = full at hf
    rw [← hf]
    exact hY.2
  intro t ht z
  have hL := (hC r 0 _ hw).2 t z.1 z.2
  rw [add_zero, and_iff_right ht.ne] at hL
  refine Iff.trans ?_ hL
  rw [he]
  simp only [Launch, ite_eq_right (not_lt.mpr ht.le)]
  rfl

lemma World.window (hw : World P X) (paths : Facts.{u}) (r : ℝ) :
    ∃ N : Ω → Counts, Clocks P N ∧
      ∀ᵐ ω ∂P, good (N ω) ∧ Aligned (N ω) (X ω) r := by
  obtain ⟨N, hn, ha⟩ := hw.atCut r
  refine ⟨N, hn, ?_⟩
  filter_upwards [ha,paths.layer.1.2 Ω P N hn] with ω h₁ h₂
  exact ⟨h₂.1,h₁⟩

end TetrominoDeposition.Sh.Crossing.Slab.III2.Plane
