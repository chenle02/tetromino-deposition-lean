/-
Le Chen. S6 insertion. Translate a code to absolute spatial sites. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.Support

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

/-- Shift the active sites, retaining the prescribed padding of unused slots. -/
def plantShift (y : ℤ) (d : Code) : Code :=
  (d.1,fun i => if i < d.1 then ((d.2 i).1, y + (d.2 i).2.1, (d.2 i).2.2)
    else (0,0,false))

def plantBand (y : ℤ) (b : Band) : Band :=
  ⟨b.span,b.sites.image (fun i => y + i)⟩

lemma plant_shift_entry (y : ℤ) {d : Code} {i : ℕ} (hi : i < d.1) :
    (plantShift y d).2 i = ((d.2 i).1, y + (d.2 i).2.1, (d.2 i).2.2) :=
  by simp [plantShift, hi]

lemma plant_shift_proper (y : ℤ) {b : Band} {d : Code} (hd : Proper b d) :
    Proper (plantBand y b) (plantShift y d) := by
  refine ⟨fun i hi => ?_,fun i j hij hj => ?_,fun i hi => ?_⟩
  · change i < d.1 at hi
    rw [plant_shift_entry y (d := d) hi]
    exact ⟨(hd.1 i hi).1,Finset.mem_image_of_mem (fun j => y + j) (hd.1 i hi).2⟩
  · change j < d.1 at hj
    rw [plant_shift_entry y (d := d) (hij.trans hj),plant_shift_entry y (d := d) hj]
    exact hd.2.1 i j hij hj
  · change d.1 ≤ i at hi
    simp [plantShift, hi.not_gt]

lemma plant_shift_added (o : Origin) (d : Code) (t : ℝ) (z : Tag) :
    Added (o.1,0) (plantShift o.2 d) t z ↔ Added o d t z := by
  constructor
  · rintro ⟨i,hi,he⟩
    change i < d.1 at hi
    change (plantShift o.2 d).2 i = (t-o.1,z.1-0,z.2) at he
    rw [plant_shift_entry o.2 (d := d) hi,sub_zero] at he
    refine ⟨i,hi,?_⟩
    have eq := congrArg (fun p : Point => (p.1,p.2.1-o.2,p.2.2)) he
    simpa only [add_sub_cancel_left] using eq
  · rintro ⟨i,hi,he⟩
    refine ⟨i,hi,?_⟩
    change (plantShift o.2 d).2 i = (t-o.1,z.1-0,z.2)
    rw [plant_shift_entry o.2 (d := d) hi,he]
    simp

lemma plant_shift_increment (o : Origin) (d : Code) (e : Bool)
    (z : Tag) (s : Graphical.Time) :
    increment (o.1,0) (plantShift o.2 d) e z s = increment o d e z s := by
  unfold increment
  apply congrArg (fun A : Finset ℕ => (A.card : ℤ))
  apply Finset.filter_congr
  intro i hi
  have hi' : i < d.1 := Finset.mem_range.mp hi
  simp [plant_shift_entry o.2 (d := d) hi']

end TetrominoDeposition.Shells.Insertion
