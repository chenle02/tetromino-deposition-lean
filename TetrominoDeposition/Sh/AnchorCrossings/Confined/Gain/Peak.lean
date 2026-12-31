/- Le Chen. D1–D3, IV.1. Reading bounded subcosts on a square path. Adapted from
Shells.GainPeak. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Probe
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.ReturnTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Confined.Gain

open Graphical (Counts Clocks)
open Shells Shells.Diameter
open Cell (AxisZ Tag)
open Refill (cost)
open Variables (Scales Shape)

variable {v r : ℝ}

/-- L:tt-repeat tests a measurable event. -/
theorem joined_read (v a s r : ℝ) (A B J : Set ℤ) :
    ∃ E, Reads (Connects v a s r A B J) E := by
  let x := before a
  let y := before (a+s)
  have key : Visible id (fun X => ∃ i, X ∈ readSet x y i ∧ (readHistory x y i X).start ∈ A ∧
      (readHistory x y i X).finish ∈ B ∧ (∀ j, probe x y j X ∈ Icc x y →
        (readHistory x y i X).site (probe x y j X) ∈ J) ∧
      0 ≤ r ∧ ∀ j k, x ≤ probe x y j X → probe x y k X ≤ y → probe x y j X ≤ probe x y k X →
        cost v ((readHistory x y i X).restrict (probe x y j X) (probe x y k X)) ≤ r) := by
    refine Visible.ex fun i => (Visible.of_meas (readSet_meas x y i)).and
      ((Visible.of_meas ((read_start x y i) (to_countable A).measurableSet)).and
      ((Visible.of_meas ((read_finish x y i) (to_countable B).measurableSet)).and
      ((Visible.all fun j => ?_).and
      ((Visible.const _).and (Visible.all fun j => Visible.all fun k => ?_)))))
    · exact (Visible.of_meas ((probe_read x y j).inside x y)).imp
        (Visible.of_meas ((read_site x y i (probe_read x y j)) (to_countable J).measurableSet))
    · refine (Visible.of_meas ((layer_const x).le (probe_read x y j))).imp
        ((Visible.of_meas ((probe_read x y k).le (layer_const y))).imp
        ((Visible.of_meas ((probe_read x y j).le (probe_read x y k))).imp
        (Visible.of_meas (measurableSet_le (Measurable.sub (measurable_const.mul
          ((probe_read x y k).1.sub (probe_read x y j).1)) ?_) measurable_const))))
      exact (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
        (restrict_read x y i (probe_read x y j) (probe_read x y k))
  refine key.congr fun X hX => ⟨?_,?_⟩
  · rintro ⟨i,hi,h1,h2,h3,h4⟩
    have hp := readHistory_valid hX hi
    exact ⟨_,hp,h1,h2,(Interior.cyl_confines_iff hX hp).mpr h3,(peak_iff hX hp).mpr h4⟩
  · rintro ⟨p,hp,h1,h2,h3,h4⟩
    obtain ⟨i,hi,rfl⟩ := (readHistory_iff hX).mp hp
    exact ⟨i,hi,h1,h2,(Interior.cyl_confines_iff hX hp).mp h3,(peak_iff hX hp).mp h4⟩

/-- It depends on the arrivals of its box only. -/
theorem joined_local {a s : ℝ} {A B J : Set ℤ} {D : Region} (h1 : D.lo ≤ a) (h2 : a+s ≤ D.hi)
    (h3 : J ⊆ D.sites) {E : Set AxisZ} (hE : Reads (Connects v a s r A B J) E) :
    D.Local (fun X => X ∈ E) := by
  have key : ∀ X Y, (∀ t ∈ Icc D.lo D.hi, ∀ z : Cell.Tag, z.1 ∈ D.sites →
      (Launch X t z ↔ Launch Y t z)) → Connects v a s r A B J X → Connects v a s r A B J Y := by
    rintro X Y he ⟨p,hp,h4,h5,hc,h6⟩
    refine ⟨p,Interior.cyl_persist hp hc fun t ht z hz => ?_,h4,h5,hc,h6⟩
    exact he t ⟨h1.trans ht.1,ht.2.trans h2⟩ z (h3 hz)
  intro X Y hX hY he
  refine propext ((hE.2 X hX).trans (Iff.trans ⟨key X Y he,key Y X ?_⟩ (hE.2 Y hY).symm))
  exact fun t ht z hz => (he t ht z hz).symm

end TetrominoDeposition.Sh.Crossing.Confined.Gain
