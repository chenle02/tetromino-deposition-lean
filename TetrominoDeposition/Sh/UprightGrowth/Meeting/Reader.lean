/- Le Chen. I1 L1–L2. Adapted from Sh/AnchorMeeting/Reader. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightGrowth.Meeting.Choice
public import TetrominoDeposition.Cell.ReadOffsets
public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Growth.Meeting

open Graphical Cell Cell.Retention

variable {n : Counts} {u : ℝ} {s r t T : Time}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Ω → Time}

/-- Use a fixed outer horizon even for a random query time. -/
def readBefore (u : ℝ) (T : Time) (n : Counts) (s : Time) (x : ℤ) : ℝ :=
  let m := stopped n (marks full) T
  stable (fun k => trunc (step (3/4)) m.1 m.2 0 T (initialLine u) k x (Ioo 0 s)) (u*x)

lemma before_meas (hn : Measurable N) (hs : Measurable S) (u : ℝ) (T : Time) (x : ℤ) :
    Measurable fun ω => readBefore u T (N ω) (S ω) x := by
  have hm := (measurable_stopped T).comp (hn.prodMk (measurable_const (a := marks full)))
  refine stable_measurable (fun k => trunc_meas (3/4) hm.fst hm.snd measurable_const 0 T k x
    (fun ω => Ioo 0 (S ω)) (fun p => ?_)) measurable_const
  exact (measurableSet_lt measurable_const (stamp_measurable hm.fst T p)).inter
    (measurableSet_lt (stamp_measurable hm.fst T p) hs)

lemma before_eq (hn : good n) (hs : s ≤ T) (u : ℝ) (x : ℤ) :
    readBefore u T n s x = leftLim (fun v => xi (3/4) n v u x) s := by
  have hy : Answer (step (3/4)) n (marks full) 0 (initialLine u) x (Ioo 0 s)
      (leftLim (fun v => xi (3/4) n v u x) s) := by
    rcases eq_or_lt_of_le (show 0 ≤ s from zero_le) with h | h
    · subst s
      rw [leftLim_eq_of_isBot (show IsBot (0 : Time) from fun _ => zero_le)]
      change Answer _ _ _ _ _ _ _
        (flow (step (3/4)) n (marks full) 0 (initialLine u) 0 x)
      rw [flow_init (reads_step (3/4)) hn.1 (marks full) (initialLine u) le_rfl]
      exact .leaf fun _ h => (h.1.not_ge h.2.le).elim
    · exact left_answer (reads_step (3/4)) hn (marks full) (initialLine u) h x
  exact stable_eq _ (hy.stabilizes (reads_step (3/4)) hn.1 (fun _ h => ⟨h.1,h.2.le.trans hs⟩))

def readOffset (u : ℝ) (T : Time) (n : Counts) (s : Time) (i : ℤ) : ℤ :=
  barChoice fun c => readBefore u T n s (i+c)

lemma offset_meas (hn : Measurable N) (hs : Measurable S) (u : ℝ) (T : Time) (i : ℤ) :
    Measurable fun ω => readOffset u T (N ω) (S ω) i := by
  have h := fun c => before_meas hn hs u T (i + c)
  exact Measurable.ite ((measurableSet_le ((h 0).add_const 1) ((h (-1)).add_const (3/4))).inter
    (measurableSet_le (h 1) (h (-1)))) measurable_const
    (Measurable.ite (measurableSet_le ((h 1).add_const (3/4)) ((h 0).add_const 1)) measurable_const measurable_const)

lemma offset_eq (hn : good n) (hs : s ≤ T) (u : ℝ) (i : ℤ) :
    readOffset u T n s i = barOffset u s n i :=
  choice_congr fun _ _ => before_eq hn hs _ _

def readParents (u : ℝ) (T : Time) (n : Counts) : Parents :=
  fun z => readOffset u T n (stamp n T z) z.1

lemma parents_meas (u : ℝ) (T : Time) : Measurable (readParents u T) :=
  Measurable.of_eval fun z =>
    offset_meas measurable_id (stamp_measurable measurable_id T z) u T z.1

lemma parents_eq (hn : good n) (u : ℝ) (T : Time) :
    readParents u T n = barParents u T n :=
  funext fun z => offset_eq hn (arrival_horizon n z.1 T z.2) u z.1

/-- Only the earlier site is needed. The read is total on bad histories. -/
def readSite (u : ℝ) (r T : Time) (closed : Bool) (n : Counts) (s : Time) (i : ℤ) : ℤ :=
  i + (readOffsets T closed (n, readParents u T n, r, s, i)).sum

lemma site_meas (hn : Measurable N) (hs : Measurable S) (u : ℝ) (r T : Time)
    (closed : Bool) (i : ℤ) : Measurable fun ω => readSite u r T closed (N ω) (S ω) i := by
  let : MeasurableSpace (List ℤ) := ⊤
  let : MeasurableSingletonClass (List ℤ) := ⟨fun _ => trivial⟩
  have hm : Measurable (readOffsets T closed) :=
    measurable_to_countable' (readOffsets_fiber T closed)
  exact measurable_const.add ((measurable_of_countable (fun l : List ℤ => l.sum)).comp
    (hm.comp (hn.prodMk (((parents_meas u T).comp hn).prodMk
      (measurable_const.prodMk (hs.prodMk measurable_const))))))

lemma site_eq (hn : good n) (hs : s ≤ T) (u : ℝ) (r : Time) (closed : Bool) (i : ℤ) :
    readSite u r T closed n s i =
      (selected n (barParents u T n) (queryTimes closed r s) i).2.1 := by
  rw [readSite, parents_eq hn, readOffsets_eq closed hn (legal u T n) hs]
  rfl

def origin (u : ℝ) (r t : Time) (n : Counts) (i : ℤ) := readSite u r t true n t i

lemma origin_meas (u : ℝ) (r t : Time) : Measurable (origin u r t) :=
  Measurable.of_eval fun i => site_meas measurable_id measurable_const u r t true i

lemma origin_eq (hn : good n) (u : ℝ) (r t : Time) :
    origin u r t n = barAncestor u r t n :=
  funext fun i => site_eq hn (le_refl t) u r true i

lemma ancestor_meas (h : Clocks P N) (u : ℝ) (r t : Time) :
    AEMeasurable (barAncestor u r t ∘ N) P :=
  ((origin_meas u r t).comp h.1).aemeasurable.congr
    ((depth_and_good h).2.mono fun _ hn => origin_eq hn _ _ _)

end TetrominoDeposition.Sh.Upright.Growth.Meeting
