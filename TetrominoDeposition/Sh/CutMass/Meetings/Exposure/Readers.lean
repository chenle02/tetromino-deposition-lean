/- Le Chen. V.1. Centre lists, mesh traces and avoiding tests. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Exposure.Choice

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

variable {m n : ℕ} {T a t L v W H : ℝ} {A : Sources} {right : Bool}
  {c : Fin m → Layer} {b : Fin m → ℤ} {X : AxisZ} {p q : History}

def Fits (a t : ℝ) (c : Fin m → Layer) : Prop :=
  ∀ i, IsLayer none (c i) ∧ c i ∈ Icc (before a) (after (a+t))

def labelled (c : Fin m → Layer) (b : Fin m → ℤ) (p : History) : Prop :=
  ∀ i, p.site (c i) = b i

def sees (T : ℝ) (A : Sources) (right : Bool) (c : Fin m → Layer) (b : Fin m → ℤ)
    (X : AxisZ) : Prop :=
  ∃ q, picked T A right X q ∧ labelled c b q

def pattern (T : ℝ) (A : Sources) (right : Bool) (c : Fin m → Layer) (b : Fin m → ℤ)
    (a L : ℝ) (D : Fin n → Finset ℤ) (X : AxisZ) : Prop :=
  ∃ q, picked T A right X q ∧ labelled c b q ∧ Trace a L D q

def passes (v a t W H : ℝ) (c : Fin m → Layer) (b : Fin m → ℤ)
    (X : AxisZ) (p : History) : Prop :=
  slab a t X p ∧ cost v p ≤ H ∧ ∀ i, |(p.site (c i) : ℝ) - b i| ≤ W

def missed (v T a t W H : ℝ) (A : Sources) (right : Bool) (c : Fin m → Layer)
    (b : Fin m → ℤ) (X : AxisZ) : Prop :=
  ∃ q, picked T A right X q ∧ labelled c b q ∧ ∃ p, passes v a t W H c b X p ∧ p.Apart q none

lemma read_label {p : AxisZ → History} (hp : Diameter.Observed id p) :
    Visible id (fun X => labelled c b (p X)) :=
  Visible.all fun i => Visible.of_meas
    (measurableSet_eq_fun (hp.site _ (layer_const (c i))) measurable_const)

lemma read_sees : ∃ E, Reads (sees T A right c b) E :=
  inspect_pick fun _ hp => read_label hp

lemma read_pattern (D : Fin n → Finset ℤ) :
    ∃ E, Reads (pattern T A right c b a L D) E := by
  have hv : Visible id (fun X => ∃ q, picked T A right X q ∧ labelled c b q ∧
      ∀ j i, i ∈ D j ↔ ProbeStops a L j X q i) := by
    refine inspect_pick fun q hq => (read_label hq).and
      (Visible.all fun j => Visible.all fun i => ?_)
    have h := inspect_stops (a := a) (L := L) hq i j
    have k : Visible id (fun _ => i ∈ D j) := Visible.const _
    exact ((k.imp h).and (h.imp k)).congr fun _ _ => iff_def.symm
  refine hv.congr fun X hX => exists_congr fun q => and_congr_right fun hq =>
    and_congr_right fun _ => ?_
  exact forall_congr' fun j => forall_congr' fun i =>
    iff_congr Iff.rfl (probe_stops_iff hX hq.1.1.1 i j)

lemma inspect_test {E : AxisZ → History → Prop}
    (h : ∀ p, Diameter.Observed id p → Visible id (fun X => E X (p X))) :
    Visible id (fun X => ∃ p, passes v a t W H c b X p ∧ E X p) := by
  have hv : Visible id (fun X => ∃ p, slab a t X p ∧
      (v*((a+t)-a) - pay p ≤ H ∧ ∀ i, |(p.site (c i) : ℝ) - b i| ≤ W) ∧ E X p) := by
    refine script fun p hp hm => Visible.and (Visible.and
      (Visible.of_meas (measurableSet_le (measurable_const.sub hm) measurable_const))
      (Visible.all fun i => ?_)) (h p hp)
    exact Visible.of_meas ((hp.site _ (layer_const (c i)))
      (Set.to_countable {z : ℤ | |(z:ℝ) - b i| ≤ W}).measurableSet)
  refine hv.congr fun X _ => exists_congr fun p => ?_
  simp only [passes, and_assoc]
  exact and_congr_right fun hp => by rw [cost,History.duration,hp.2.1,hp.2.2]; rfl

lemma read_test : ∃ E, Reads (fun X => ∃ p, passes v a t W H c b X p) E := by
  have h := inspect_test (v := v) (a := a) (t := t) (W := W) (H := H) (c := c) (b := b)
    (E := fun _ _ => True) fun _ _ => Visible.const _
  exact h.congr fun _ _ => by simp

lemma read_missed (ha : 0 ≤ a) (hu : a+t ≤ T) :
    ∃ E, Reads (missed v T a t W H A right c b) E := by
  have h : Visible id (fun X => ∃ q, picked T A right X q ∧ labelled c b q ∧
      ∃ p, passes v a t W H c b X p ∧ StandsApart a t X p q) :=
    inspect_pick fun _ hq => (read_label hq).and (inspect_test fun _ hp => inspect_apart hp hq)
  refine h.congr fun X hX => exists_congr fun q => and_congr_right fun hq =>
    and_congr_right fun _ => exists_congr fun p => and_congr_right fun hp => ?_
  exact (apart_iff hX hp.1 hq.1.1 (inner_band ha hu)).symm

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Exposure
