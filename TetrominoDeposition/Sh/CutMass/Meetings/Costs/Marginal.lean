/- Le Chen. V.2. Transfer the closed slab to square counts. Adapted from
Sh/CutMass/Free/Marginal.lean, Supply.Free.marginal, retaining the locality argument
on [−T,0]. -/
module

public import TetrominoDeposition.Sh.CutMass.MeetingsTarget
public import TetrominoDeposition.Sh.Anchor.Base
public import TetrominoDeposition.Cell.QuietCut
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Costs

open Graphical Shells Anchor
open Shells.Variables (Scales)
open Sh.SlabCost (cost)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {v ε C y : ℝ} {k : ℕ} {T : Time} {F : Shells.Variables.Shape}

/-- Locality on [−T,0] permits the other axis to be empty. Both
endpoints read the second axis and are almost surely quiet. -/
theorem marginal (hN : Clocks P N) {E : Set Cell.AxisZ}
    (hlocal : (Diameter.Region.mk (-(T:ℝ)) (-(T:ℝ)+T) univ).Local (fun X => X ∈ E))
    (hp : (P.prod P).real {ω | Prod.map (Cell.stored N (fun _ => full))
      (Cell.stored N (fun _ => full)) ω ∉ E} ≤ C * Real.exp (-y))
    (hrun : ∀ X, RegularAxis X →
      (∀ z, ¬ Launch X (-(T:ℝ)) z ∧ ¬ Launch X (-(T:ℝ)+T) z) → X ∈ E →
      SlabCost.Comparison S v F ε C k (-(T:ℝ)) T 0 y X) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ C * Real.exp (-y) ∧
      ∀ ω ∈ G, SlabCost.Comparison S v F ε C k (-(T:ℝ)) T 0 y (axis (N ω)) := by
  let bad := {ω | ¬ SlabCost.Comparison S v F ε C k (-(T:ℝ)) T 0 y (axis (N ω))}
  let f := Cell.stored N (fun _ => full)
  have hq : ∀ᵐ ω ∂P, ∀ i, ¬ ring (N ω) i T := ae_all_iff.mpr fun i => Cell.quiet_at hN i _
  have h₁ := (Measure.quasiMeasurePreserving_fst (ν := P)).ae (regular_ae hN)
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ := P)).ae ((regular_ae hN).and hq)
  have hsub : (P.prod P) (univ ×ˢ bad) ≤ (P.prod P) {ω | Prod.map f f ω ∉ E} := by
    apply measure_mono_ae
    filter_upwards [h₁,h₂] with ω ha hb
    intro hw he
    have hX : RegularAxis (Prod.map f f ω) :=
      ⟨N ω.1,N ω.2,full,full,ha,hb.1,rfl⟩
    have hY := axis_regular hb.1
    apply hw.2
    refine hrun _ hY ?_ ?_
    · rintro ⟨i,e⟩
      rw [neg_add_cancel,launch_pre hb.1]
      refine ⟨fun h => hb.2 i h.1,?_⟩
      rw [show (0:ℝ) = -(↑(0:Time):ℝ) by simp,launch_pre hb.1]
      exact fun h => lt_irrefl _ h.1.1
    · have same := hlocal _ _ hX hY (by
        intro t ht z _
        have h : ¬0 < t := not_lt.mpr (ht.2.trans_eq (neg_add_cancel _))
        simp only [Launch,ite_eq_right h]
        rfl)
      exact (Iff.of_eq same).mp he
  rw [Measure.prod_prod,measure_univ,one_mul] at hsub
  refine ⟨(toMeasurable P bad)ᶜ,(measurableSet_toMeasurable _ _).compl,?_,?_⟩
  · rw [compl_compl,Measure.real,measure_toMeasurable]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hsub).trans hp
  · exact fun ω h => Classical.byContradiction fun hb => h (subset_toMeasurable P bad hb)

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Costs
