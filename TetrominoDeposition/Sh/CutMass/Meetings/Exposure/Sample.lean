/- Le Chen. V.1. The translated record and its law at a fixed origin. Book, Chapters 16 and
20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Exposure.Transport
public import TetrominoDeposition.Shells.AxisShift.Closure
public import TetrominoDeposition.Sh.Physical
public import TetrominoDeposition.Cell.Uncoloured

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Exposure

open Graphical (Time Counts Clocks)
open Shells Shells.Diameter Shells.Selected
open Cell (AxisZ Tag RecordZ stored)
open Anchor (Sources fromList pay)
open SlabCost (cost)
universe u

open Anchor (axis)
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma sample (h : MarkedClocks 1 P N (fun _ => full)) (T : Time) {e : ℝ} (he : e ≤ 0) :
    let Q := P.map (stored N (fun _ => full))
    ∃ X : Ω × Ω → AxisZ, MeasurePreserving X (P.prod P) (Q.prod Q) ∧
      ∀ᵐ w ∂P.prod P, RegularAxis (X w) ∧ Align T (N w.2) (X w) ∧
        ∀ z, ¬ Launch (axis (N w.2)) e z := by
  intro Q
  let g := stored N (fun _ => full)
  let f := Prod.map g g
  have hg : MeasurePreserving g P Q := ⟨Cell.stored_meas h,rfl⟩
  obtain ⟨C,_,hc,hl⟩ := axisShift.{u}
  obtain ⟨hpres,hlaunch⟩ := hl 1 Ω P N (fun _ => full) h (-(T:ℝ)) 0
  refine ⟨C (-(T:ℝ)) 0 ∘ f,hpres.comp (hg.prod hg),?_⟩
  filter_upwards [hlaunch, AxisShift.quiet_pair h e] with w hw hq
  refine ⟨(hc _ _ _ hq.1).1,?_,?_⟩
  · rintro t ht ⟨i,b⟩
    have h₁ := hw t i b
    rw [add_zero] at h₁
    refine h₁.trans ?_
    have hn : ¬ 0 < t + -(T:ℝ) := by linarith [ht.2]
    simp only [Launch,ite_eq_right hn]
    rfl
  · intro z hz
    apply hq.2 z
    simp only [Launch,ite_eq_right (not_lt.mpr he)] at hz ⊢
    exact hz

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Exposure
