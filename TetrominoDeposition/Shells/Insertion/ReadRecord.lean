/-
Le Chen. S6 insertion. Convert the stored integer paths and read positive increments. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.Records
public import TetrominoDeposition.Cell.AxisReader
public import TetrominoDeposition.Shells.Diameter.ReadOccurrence
public import TetrominoDeposition.Shells.Interior.GridJump

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)
open Graphical (Time)

def natRecord (x : Cell.RecordZ) : Cell.ClockField := fun z t => (x z t).toNat

lemma natRecord_meas : Measurable natRecord :=
  Measurable.of_eval fun z => Measurable.of_eval fun t =>
    (measurable_of_countable Int.toNat).comp ((measurable_pi_apply z).eval (a := t))

lemma read_axis_meas : Measurable axis := natRecord_meas.prodMap natRecord_meas

lemma axis_store (x : Cell.Axis) : axis (store x) = x := by
  apply Prod.ext <;> funext z t <;> simp [axis,store,Cell.storeField]

variable {X : AxisZ}

lemma read_halves (hx : RegularAxis X) : Selected.GoodHalf X.1 ∧ Selected.GoodHalf X.2 := by
  obtain ⟨n,m,b,c,hn,hm,rfl⟩ := hx
  exact ⟨⟨n,b,hn,rfl⟩,⟨m,c,hm,rfl⟩⟩

lemma read_store (hx : RegularAxis X) : store (axis X) = X :=
  Prod.ext (read_halves hx).1.toNat (read_halves hx).2.toNat

lemma read_paths (hx : RegularAxis X) :
    Cell.ClockPaths (axis X).1 ∧ Cell.ClockPaths (axis X).2 := by
  have h (e : Bool) (z : Tag) := Diameter.streams_regular hx e z.2 z.1
  constructor
  · intro z
    exact ⟨(h true z).1,(h true z).2.1,(h true z).2.2.1⟩
  · intro z
    exact ⟨(h false z).1,(h false z).2.1,(h false z).2.2.1⟩

def forward (X : AxisZ) (z : Tag) (t : ℝ) := (axis X).1 z t.toNNReal
def reverseOpen (X : AxisZ) (z : Tag) (t : ℝ) := leftLim ((axis X).2 z) (-t).toNNReal

lemma forward_mono (hx : RegularAxis X) (z : Tag) : Monotone (forward X z) :=
  fun _ _ h => ((read_paths hx).1 z).2.1 (Real.toNNReal_mono h)

lemma reverseOpen_anti (hx : RegularAxis X) (z : Tag) : Antitone (reverseOpen X z) :=
  fun _ _ h => ((read_paths hx).2 z).2.1.leftLim (Real.toNNReal_mono (neg_le_neg h))

lemma forward_jump (hx : RegularAxis X) (z : Tag) {l r : ℝ} (hlr : l ≤ r) :
    forward X z l < forward X z r ↔
      ∃ t : ℝ, 0 < t ∧ t ∈ Ioc l r ∧ Launch X t z := by
  have h : forward X z l < forward X z r ↔ 0 < Interior.gridCount X.1 z l r :=
    Nat.sub_pos_iff_lt.symm
  rw [h,Interior.grid_jump (read_halves hx).1 z hlr]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  simp only [Launch,Selected.HalfJump,ite_eq_left ht,abs_of_pos ht]

end TetrominoDeposition.Shells.Insertion
