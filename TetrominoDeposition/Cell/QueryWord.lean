/-
Le Chen. Reading shared parent paths and transforming the input. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.IndexMeas
public import TetrominoDeposition.Cell.ParentRead

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {C D : Parents} {s r t u v : Time}
  {w a d : Set Time} {x y z c e : ℤ} {l m : List ℤ} {k : ℕ}

variable {stay : Bool} {R : Bits} {h : Profile ℝ} {T : Time} {g : Mark}

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
  {H : Ω → Profile ℝ} {F : Ω → Parents} {W : Ω → Set Time}

abbrev PathQuery := Counts × Parents × Time × Time × ℤ

def readOffsets (T : Time) (top : Bool) (p : PathQuery) : List ℤ :=
  Graphical.pick (indexedPath p.1 p.2.1 T (queryTimes top p.2.2.1 p.2.2.2.1) p.2.2.2.2) id []

lemma query_tests (T : Time) (top : Bool) (l : List ℤ) :
    MeasurableSet {p : PathQuery | indexedPath p.1 p.2.1 T
      (queryTimes top p.2.2.1 p.2.2.2.1) p.2.2.2.2 l} := by
  let W := fun p : PathQuery => queryTimes top p.2.2.1 p.2.2.2.1
  have hw (y i) : MeasurableSet {p : PathQuery | arrival p.1 y T i ∈ W p} := by
    have ma : Measurable fun p : PathQuery => arrival p.1 y T i :=
      (measurable_arrival y T i).comp measurable_fst
    cases top
    · exact (measurableSet_lt measurable_snd.snd.fst ma).inter
        (measurableSet_lt ma measurable_snd.snd.snd.fst)
    · exact (measurableSet_lt measurable_snd.snd.fst ma).inter
        (measurableSet_le ma measurable_snd.snd.snd.fst)
  have he : {p : PathQuery | indexedPath p.1 p.2.1 T (W p) p.2.2.2.2 l} =
      {p : PathQuery | ∃ y : ℤ, p.2.2.2.2 = y ∧ indexedPath p.1 p.2.1 T (W p) y l} := by
    ext p
    simp
  change MeasurableSet {p : PathQuery | indexedPath p.1 p.2.1 T (W p) p.2.2.2.2 l}
  rw [he]
  exact test_exists fun y =>
    (measurableSet_eq_fun measurable_snd.snd.snd.snd measurable_const).inter
      (indexed_meas measurable_fst measurable_snd.fst hw y l)

lemma readOffsets_fiber (T : Time) (top : Bool) (l : List ℤ) :
    MeasurableSet {p | readOffsets T top p = l} := by
  let : MeasurableSpace (List ℤ) := ⊤
  have hm : Measurable (readOffsets T top) :=
    measurable_pick (f:=fun _ => id) (a:=fun _ => []) (query_tests T top) (fun _ => measurable_const) measurable_const
  exact hm (t:={l}) trivial

end TetrominoDeposition.Cell
