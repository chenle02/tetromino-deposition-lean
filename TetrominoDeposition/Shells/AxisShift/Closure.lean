/-
Le Chen. The stored field reader at a deterministic origin. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.AxisShift.Motion
public import TetrominoDeposition.Shells.AxisShift.Storage
public import TetrominoDeposition.Shells.AxisShift.Quiet
public import TetrominoDeposition.Cell.AxisClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Shells

namespace AxisShift

open Cell (Axis ClockPaths storeField recenter)

lemma lift_motion (C : ℝ → ℤ → Axis → Axis)
    (hc : ∀ a d (x : Axis), ClockPaths x.1 → ClockPaths x.2 → C a d x = recenter a d x)
    (a : ℝ) (d : ℤ) (X : Cell.AxisZ) (hr : RegularAxis X) :
    RegularAxis (liftReader C a d X) ∧
    ∀ t i e, Launch (liftReader C a d X) t (i,e) ↔ t ≠ 0 ∧ Launch X (t+a) (i+d,e) := by
  obtain ⟨n,m,b,c,hn,hm,rfl⟩ := hr
  let x : Axis := (Cell.fieldOf n b,Cell.fieldOf m c)
  have he := hc a d x (field_paths_of_regular hn b) (field_paths_of_regular hm c)
  have hs : liftReader C a d (storeField (Cell.fieldOf n b),storeField (Cell.fieldOf m c)) =
      (storeField (recenter a d x).1,storeField (recenter a d x).2) := by
    rw [← he]
    exact lift_store C a d x
  rw [hs]
  exact motion a d x ⟨n,m,b,c,hn,hm,rfl⟩

end AxisShift

open AxisShift

/-- Store the single jointly measurable field reader. At each fixed
origin, quietness of the cut removes the exception in the launch law. -/
theorem axisShift.{u} : AxisShift.{u} := by
  obtain ⟨C,hm,hc,hl⟩ := Cell.axisTranslation.{u}
  refine ⟨liftReader C,lift_meas hm,lift_motion C hc,?_⟩
  intro α Ω _ P _ N B h g f Q μ a d
  refine ⟨lift_preserving h C a d ((hl α Ω P N B h).2 a d),?_⟩
  filter_upwards [quiet_pair h a] with w hw
  intro t i e
  rw [(lift_motion C hc a d (f w) hw.1).2]
  refine ⟨And.right,fun hj => ⟨?_,hj⟩⟩
  rintro rfl
  rw [zero_add] at hj
  exact hw.2 (i+d,e) hj

end TetrominoDeposition.Shells
