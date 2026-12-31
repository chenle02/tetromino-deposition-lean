/- Le Chen. P:sh-chord B2–B3. An output-centred rule for arbitrary real tilt. -/
module

public import TetrominoDeposition.Cell.DirectionSelect
public import TetrominoDeposition.Graphical.Space

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.ChordEdge.Near

open Graphical Cell

/-- Read a stopped catalogue. Return the least maximizing displacement
and its ordinary (untilted) reward. -/
def tilted (t : Time) (u : ℝ) (r : Counts × Marks) : ℤ × ℤ :=
  Graphical.pick (firstTest (tested r 0 (initialWindow t) .output) .output u) id (0,0)

lemma measurable_tilted (t : Time) (u : ℝ) : Measurable (tilted t u) := by
  refine measurable_pick (p := fun r => firstTest (tested r 0 (initialWindow t) .output) .output u)
    (f := fun _ => id) (a := fun _ => (0,0)) ?_ (fun _ => measurable_const) measurable_const
  exact fun p => (tested_meas _ _ _ p).inter (test_forall fun q =>
    test_imp (tested_meas _ _ _ q) (test_const
      (pay .output u q ≤ pay .output u p ∧ (pay .output u q = pay .output u p → p.1 ≤ q.1))))

lemma tilted_spec {n : Counts} (hn : good n) (hd : exactDepth n) (b : Marks) (t : Time)
    (u : ℝ) (y : ℤ) :
    let z := tilted t u (stopped (shift y n) (shiftMarks y b) t)
    passage n b 0 t (y + z.1) y = ↑z.2 ∧
      (z.2 : ℝ) + u * (z.1 : ℝ) = lineScore n b y (initialWindow t) .output u := by
  let w := initialWindow t
  have he : tested (stopped (shift y n) (shiftMarks y b) t) 0 w .output =
      choices n b y w .output := by
    have he' : tested (stopped (shift y n) (shiftMarks y b) t) 0 w .output =
        tested (shift y n,shiftMarks y b) 0 w .output := by
      ext p
      simp only [tested, Set.mem_ofPred_eq, past_probe (regular_shift hn.1 y) (shiftMarks y b)
        (show w.val.2 ≤ t from le_rfl)]
    rw [he',tested_shift hn,zero_add,tested_eq hn]
  have hm := score_is_max (b := b) (w := w) (z := y) (side := .output) (u := u) hn hd
  have hf := least_winner (b := b) (w := w) (z := y) (side := .output) (u := u) hn hd
  let i := (scores n b y w .output u).2
  obtain ⟨q,hq,eq⟩ := hf.1
  have test : firstTest (choices n b y w .output) .output u (i,q) := by
    refine ⟨hq,?_⟩
    rintro ⟨j,a⟩ ha
    exact ⟨(hm.2 (Set.mem_image_of_mem _ ha)).trans eq.ge,
      fun e => hf.2 ⟨a,ha,e.trans eq⟩⟩
  dsimp only [tilted]
  rw [he, Graphical.pick_eq _ _ (unique_first test)]
  exact ⟨hq,by simpa [pay, EndFixed.start, EndFixed.finish, i] using eq⟩

end TetrominoDeposition.Sh.ChordEdge.Near
