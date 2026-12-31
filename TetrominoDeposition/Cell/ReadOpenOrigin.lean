/-
Le Chen. Eligibility of a proposed launch from the retained past. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.MarkedTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {p q : ParentHistory} {K L : Bits} {r s t T v : Time} {i j : ℤ}
  {a b : Bool} {u : ℝ} {w : Set Time} {l : List ℤ}

abbrev LaunchSite := (ParentHistory × Time) × ℤ
abbrev LaunchQuery := LaunchSite × Bool × Bool

def parentInputAt (u : ℝ) (p : ParentHistory) : ParentInput :=
  (p.1.1,p.1.2,initialLine u,p.2)

def readOpenOrigin (u : ℝ) (r T : Time) (x : LaunchSite) :=
  let C := readChoices 0 T true (parentInputAt u x.1.1)
  x.2 + (readOffsets T false (x.1.1.1.1,C,r,x.1.2,x.2)).sum

lemma readOpen_meas (u : ℝ) (r T : Time) : Measurable (readOpenOrigin u r T) := by
  let : MeasurableSpace (List ℤ) := ⊤
  let : MeasurableSingletonClass (List ℤ) := ⟨fun _ => trivial⟩
  have hm : Measurable (readOffsets T false) :=
    measurable_to_countable' (readOffsets_fiber T false)
  have hp : Measurable (parentInputAt u) := measurable_fst.fst.prodMk
    (measurable_fst.snd.prodMk (measurable_const.prodMk measurable_snd))
  have hc := (readChoices_meas 0 T true).comp hp
  exact measurable_snd.add ((measurable_of_countable (fun l : List ℤ => l.sum)).comp
    (hm.comp (measurable_fst.fst.fst.fst.prodMk
      ((hc.comp measurable_fst.fst).prodMk
        (measurable_const.prodMk (measurable_fst.snd.prodMk measurable_snd))))))

lemma readOpen_eq (hp : good p.1.1) (ht : t ≤ T) (u : ℝ) (r : Time) (i : ℤ) :
    readOpenOrigin u r T ((p,t),i) = openOrigin u r t p i := by
  simp only [readOpenOrigin,parentInputAt,readChoices_eq hp,
    readOffsets_eq false hp (parents_legal _ _ _ _ _ _ _) ht]
  exact congrArg (fun l : List ℤ => i + l.sum)
    ((sameBefore.self p t).word hp hp (w:=Ioo r t) (fun _ hv => hv.2) ht le_rfl u i)

end TetrominoDeposition.Cell
