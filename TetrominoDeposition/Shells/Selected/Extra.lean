/-
Le Chen. Reading one extra jump in the first half of an axis. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.TracePass
public import TetrominoDeposition.Shells.Selected.PatchInsert
public import TetrominoDeposition.Shells.Selected.PatchBand

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Cell (AxisZ Tag RecordZ ClockField storeField stored clocksOf insertAt)
open Graphical (Time Counts)
variable {n : ℕ} {D : Fin n → Finset ℤ} {a t L u : ℝ} {z : Tag}
  {X Y : AxisZ} {x y f : RecordZ} {Z : ClockField} {E B : Set AxisZ}

lemma half_launch (hu : 0 < u) :
    Launch (x,f) u z ↔ HalfJump x u.toNNReal z := by
  simp only [Launch,HalfJump,ite_eq_left hu,abs_of_pos hu]

lemma axis_extra (hu : 0 < u) (s : Prop)
    (h : ∀ v w, HalfJump y v w ↔ HalfJump x v w ∨ (v = u.toNNReal ∧ w = z ∧ s))
    (b : ℝ) (w : Tag) :
    Launch (y,f) b w ↔ Launch (x,f) b w ∨ (b = u ∧ w = z ∧ s) := by
  by_cases hb : 0 < b
  · have he : b.toNNReal = u.toNNReal ↔ b = u := by
      refine ⟨fun hv => ?_,fun hv => congrArg Real.toNNReal hv⟩
      simpa only [Real.coe_toNNReal _ hb.le, Real.coe_toNNReal _ hu.le] using
        congrArg (fun t : Time => (t:ℝ)) hv
    rw [half_launch hb,half_launch hb,h,he]
  · simp only [Launch,ite_eq_right hb,show b ≠ u from fun h => hb (h.symm ▸ hu),
      false_and,or_false]

lemma extra_rise (hr : Rises E) (hy : GoodHalf (storeField Z)) (hf : GoodHalf f)
    (hu : 0 < u) (hq : ∀ w, ¬ HalfJump (storeField Z) u.toNNReal w)
    (hE : (storeField Z,f) ∈ E) : (storeField (insertAt z u.toNNReal Z),f) ∈ E := by
  obtain ⟨hy',hk⟩ := quiet_insert hy (Real.toNNReal_pos.mpr hu) hq z
  refine hr _ _ (hy.axis hf) (hy'.axis hf) u z
    (fun w h => hq w ((half_launch hu).mp h)) ?_ hE
  intro b w
  simpa only [and_true] using axis_extra (x := storeField Z) (z := z) (f := f)
    (y := storeField (insertAt z u.toNNReal Z)) hu True
    (by simpa only [and_true] using hk) b w

lemma extra_safe (h : SafePair x (storeField Z)) (hu : 0 < u)
    (hx : ∀ w, ¬ HalfJump x u.toNNReal w) (hy : ∀ w, ¬ HalfJump (storeField Z) u.toNNReal w)
    (z : Tag) : SafePair x (storeField (insertAt z u.toNNReal Z)) := by
  obtain ⟨hg,hj⟩ := quiet_insert h.2.1 (Real.toNNReal_pos.mpr hu) hy z
  refine ⟨h.1,hg,fun t v w hv hw => ?_⟩
  rcases (hj t w).mp hw with ho|⟨rfl,_⟩
  · exact h.2.2 t v w hv ho
  · exact hx v hv

end TetrominoDeposition.Shells.Selected
