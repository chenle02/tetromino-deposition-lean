/-
Le Chen. T:sh-order, I13e–g. D3. The same finite band at every translated origin. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Basic
public import TetrominoDeposition.Shells.Lines.SingleAct
public import TetrominoDeposition.Shells.Diameter.GridCover
public import TetrominoDeposition.Shells.Insertion.AtomDrop
public import TetrominoDeposition.Shells.Insertion.PlantShift
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Crossing

open Shells
open Cell (AxisZ Tag)
open Shells.Variables (Scales)
open Shells.Diameter (Region)
open Shells.Lines (Clock Datum Adds Agree Change Coupled Allowed)

open Insertion

namespace Strip

def home (q : Strip) : Strip := {q with a := 0, z := 0}

def whole (q : Strip) : Region := ⟨q.a, q.a+q.d*q.r, univ⟩

variable {q : Strip} {read : Reader} {X Y : Clock} {i : ℤ} {t : ℝ} {z : Tag}

lemma sites : i ∈ q.core.sites ↔ i-q.z ∈ q.band.sites := by
  change |(i:ℝ) - q.z| ≤ (q.D+1)*q.S.W q.r ↔
    i-q.z ∈ Diameter.grid ((q.D+1)*q.S.W q.r)
  rw [Diameter.grid_mem,Int.cast_sub]

lemma home_site : i ∈ q.home.core.sites ↔ i ∈ q.band.sites := by
  rw [sites]
  change i-0 ∈ q.band.sites ↔ _
  rw [sub_zero]

lemma inside_iff : Inside q.band (q.a,q.z) t i ↔
    t ∈ Ioo q.core.lo q.core.hi ∧ i ∈ q.core.sites :=
  and_congr Iff.rfl sites.symm

lemma read_meas (hr : Extraction read) (hq : 0 < q.d*q.r) :
    Measurable (fun X : Clock => read q.band (q.a,q.z) X.1) :=
  (hr q.band hq).1.comp (measurable_const.prodMk measurable_subtypeVal)

lemma read_eq (hr : Extraction read) (hq : 0 < q.d*q.r) (he : Agree q.core X.1 Y.1) :
    read q.band (q.a,q.z) X.1 = read q.band (q.a,q.z) Y.1 := by
  have hx := (hr q.band hq).2 (q.a,q.z)
  refine Common.proper_ext (hx _ X.2).1 (hx _ Y.2).1 fun t z => ?_
  rw [(hx _ X.2).2.1,(hx _ Y.2).2.1]
  refine and_congr_right fun ht => and_congr_right fun hz => he _ ?_ _ ?_
  · change q.a ≤ q.a+t ∧ q.a+t ≤ q.a+q.band.span
    exact ⟨le_add_of_nonneg_right ht.1.le,add_le_add le_rfl ht.2.le⟩
  · rw [sites]
    simpa only [add_sub_cancel_left] using hz

lemma whole_core (h : Agree q.whole X.1 Y.1) : Agree q.core X.1 Y.1 :=
  fun t ht z _ => h t ht z trivial

lemma added_shift (q : Strip) (d : Code) (t : ℝ) (z : Tag) :
    Added (q.a,q.z) d (t+q.a) (z.1+q.z,z.2) ↔ Holds d t z := by
  simp only [Added,add_sub_cancel_right]

lemma added_home (d : Code) (t : ℝ) (z : Tag) :
    Added (0,0) d t z ↔ Holds d t z := by simp only [Added,sub_zero]

lemma read_zero (hr : Extraction read) (hq : 0 < q.d*q.r) (X : Clock) :
    Holds (read q.band (0,0) X.1) t z ↔
    t ∈ Ioo (0:ℝ) q.band.span ∧ z.1 ∈ q.band.sites ∧ Launch X.1 t z := by
  simpa only [zero_add] using ((hr q.band hq).2 (0,0) _ X.2).2.1 t z

end Strip

end TetrominoDeposition.Sh.Upright.Crossing
