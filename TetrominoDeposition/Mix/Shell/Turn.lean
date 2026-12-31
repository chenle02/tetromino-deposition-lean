/-
Le Chen. L:mix-shell, the turned field and its crop. The change of origin to the outer end of
a shell is written with one measurable choice, and what the turned field shows next to the new
origin is a function of the crop of the shell alone. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.Positive
public import TetrominoDeposition.Mix.Shell.Slab
public import TetrominoDeposition.Shells.AxisShift.Closure
import TetrominoDeposition.Cell.ElapsedRings
import TetrominoDeposition.Cell.PhysicalModulusBridge

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped NNReal

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Graphical (Counts Time regular stopped)
open Cell (RecordZ AxisZ Bits Tag ClockField ClockPaths storeField fieldOf stored stream)
open Shells (Launch RegularAxis)

universe v

/-- One measurable change of origin for all cuts. -/
def mover : ℝ → ℤ → Cell.Axis → Cell.Axis := Cell.axisTranslation.{v}.choose

lemma mover_meas : Measurable fun w : ℝ × ℤ × Cell.Axis => mover.{v} w.1 w.2.1 w.2.2 :=
  Cell.axisTranslation.{v}.choose_spec.1

lemma mover_eq (a : ℝ) (d : ℤ) (x : Cell.Axis) (h1 : ClockPaths x.1) (h2 : ClockPaths x.2) :
    mover.{v} a d x = Cell.recenter a d x := Cell.axisTranslation.{v}.choose_spec.2.1 a d x h1 h2

lemma mover_law {S : Type v} [MeasurableSpace S] (X : Diagram S) (a : ℝ) (d : ℤ) :
    let Q := X.law.map fun ω => fieldOf (X.N ω) (X.B ω)
    MeasurePreserving (mover.{v} a d) (Q.prod Q) (Q.prod Q) := by
  have := X.prob
  exact (Cell.axisTranslation.{v}.choose_spec.2.2 X.α S X.law X.N X.B X.clocks).2 a d

/-- The field seen from the new origin T. -/
def turnAxis (T : Time) : AxisZ → AxisZ := Shells.AxisShift.liftReader mover.{v} T 0

lemma turnAxis_meas (T : Time) : Measurable (turnAxis.{v} T) :=
  (Shells.AxisShift.lift_meas mover_meas.{v}).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

lemma turnAxis_turned (T : Time) {Y : AxisZ} (h : RegularAxis Y) :
    Turned T Y (turnAxis.{v} T Y) := by
  have k := Shells.AxisShift.lift_motion mover.{v} mover_eq T 0 Y h
  refine ⟨k.1, ?_⟩
  rintro u ⟨i, e⟩
  simpa [turnAxis] using k.2 u i e

lemma turnAxis_law {S : Type v} [MeasurableSpace S] (X : Diagram S) (T : Time) :
    let Q := X.law.map (stored X.N X.B)
    MeasurePreserving (turnAxis.{v} T) (Q.prod Q) (Q.prod Q) := by
  have := X.prob
  exact Shells.AxisShift.lift_preserving X.clocks mover.{v} T 0
    (mover_law X T 0)

/-- Next to the new origin the turned field counts the old launches backwards. -/
lemma turnAxis_near (T : Time) {x y : ClockField} (hx : ClockPaths x) (hy : ClockPaths y)
    (p : Tag) {t : Time} (ht : t ≤ T) :
    (turnAxis.{v} T (storeField x, storeField y)).2 p t =
      ((leftLim (x p) T - leftLim (x p) (T-t) : ℕ) : ℤ) := by
  unfold turnAxis
  have e := Shells.AxisShift.lift_store mover.{v} T 0 (x, y)
  dsimp only at e
  rw [e, mover_eq T 0 (x, y) hx hy]
  simp only [Cell.recenter, T.coe_nonneg, ite_true, Real.toNNReal_coe, Cell.moveForward,
    storeField, add_zero, tsub_eq_zero_of_le ht, (hy _).1]

/-- What the turned field shows, read from the crop c of the shell. -/
def turnCrop (l : Time) (c : RecordZ) : RecordZ := cropAt 0 l (turnAxis.{v} l (c, 0)).2

lemma turnCrop_meas (l : Time) : Measurable (turnCrop.{v} l) :=
  (cropAt_meas 0 l).comp (measurable_snd.comp ((turnAxis_meas l).comp
    (measurable_id.prodMk measurable_const)))

variable {n m : Counts}

/-- **The turned field next to its origin** depends on the crop alone. -/
theorem turn_crop (hn : regular n) (hm : regular m) (b b' : Bits) {a l : Time}
    (hq : ∀ i, ¬ Graphical.ring n i a) :
    cropAt 0 l (turnAxis.{v} (a+l) (storeField (fieldOf n b), storeField (fieldOf m b'))).2 =
      turnCrop.{v} l (cropAt a l (storeField (fieldOf n b))) := by
  -- the crop as a field of clocks
  let h (e : Bool) : Counts := (stopped (stream e n b) (fun _ => (0,false)) (a+l)).1
  have rs (e : Bool) : regular (stream e n b) := ((Cell.decomposition n hn b).2 e).1
  have rh (e : Bool) : regular (h e) :=
    Cell.PhysicalModulus.regular_stopped (rs e) _ _
  let g : ClockField := fun p => Cell.elapsed a (h p.2) p.1
  have hg : ClockPaths g := fun p => by
    have k := Cell.elapsed_regular (rh p.2) a p.1
    exact ⟨k.1, k.2.1, k.2.2.1⟩
  have h0 : ClockPaths (fun _ _ => 0) := fun p => ⟨rfl, monotone_const, IsCadlag.const⟩
  have ha (p : Tag) : h p.2 p.1 a = fieldOf n b p a := by
    change stream p.2 n b p.1 (min a (a+l)) = _
    rw [min_eq_left le_self_add]
    rfl
  have ec : cropAt a l (storeField (fieldOf n b)) = storeField g := by
    funext p t
    have hmono := (rs p.2 p.1).2.1 (show a ≤ a + min t l from le_self_add)
    change ((stream p.2 n b p.1 (a + min t l) : ℕ) : ℤ) - (stream p.2 n b p.1 a : ℕ) =
      ((stream p.2 n b p.1 (min (a+t) (a+l)) - h p.2 p.1 a : ℕ) : ℤ)
    rw [ha, min_add_add_left]
    exact (Nat.cast_sub hmono).symm
  -- left limits of the crop
  have left (p : Tag) {u : Time} (hu : u ≤ l) :
      fieldOf n b p a + leftLim (g p) u = leftLim (fieldOf n b p) (a+u) := by
    rcases eq_zero_or_pos u with rfl | hu0
    · have z : leftLim (g p) 0 = 0 := by
        rw [leftLim_eq_of_isBot (show IsBot (0 : Time) from fun _ => bot_le)]
        exact (hg p).1
      rw [z, add_zero, add_zero]
      have hr : ¬ Graphical.ring (stream p.2 n b) p.1 a := fun k =>
        hq p.1 ((Cell.stream_ring hn b p.2).1 k).1
      rcases eq_zero_or_pos a with rfl | ha0
      · rw [leftLim_eq_of_isBot (show IsBot (0 : Time) from fun _ => bot_le)]
      · refine le_antisymm (not_lt.1 fun k => hr ⟨ha0, k⟩) ?_
        exact ((rs p.2) p.1).2.1.leftLim_le le_rfl
    · have k := Cell.elapsed_left (rh p.2) hu0 a p.1
      rw [ha] at k
      refine k.trans ?_
      exact Cell.PhysicalModulus.stopped_leftLim (stream p.2 n b) _ (a+l) (a+u) p.1
        (add_le_add_right hu a)
  have paths {k : Counts} (hk : regular k) (c : Bits) : ClockPaths (fieldOf k c) :=
    Shells.AxisShift.field_paths_of_regular hk c
  have z0 : (0 : RecordZ) = storeField (fun _ _ => 0) := by
    funext p t
    simp [storeField]
  rw [ec, turnCrop, z0]
  funext p t
  have ht : min t l ≤ l := min_le_right _ _
  have e : a + l - min t l = a + (l - min t l) := add_tsub_assoc_of_le ht a
  simp only [cropAt, zero_add]
  rw [turnAxis_near _ (paths hn b) (paths hm b') p (ht.trans le_add_self),
    turnAxis_near _ (paths hn b) (paths hm b') p zero_le,
    turnAxis_near _ hg h0 p ht, turnAxis_near _ hg h0 p zero_le, e]
  simp only [tsub_zero, tsub_self, Nat.cast_zero]
  rw [← left p le_rfl, ← left p (tsub_le_self : l - min t l ≤ l), Nat.add_sub_add_left]

end TetrominoDeposition.Mix.Shell
