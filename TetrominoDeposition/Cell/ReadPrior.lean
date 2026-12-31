/-
Le Chen. Reading shared parent paths and transforming the input. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.ParentReadTarget
public import TetrominoDeposition.Cell.ParentSelectionClosure
public import TetrominoDeposition.Cell.OneCellLaw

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

/-- Read the left limit at an arbitrary time up to the horizon by
stabilizing the search on an open interval. -/
def readPrior (s T : Time) (n : Counts) (b : Bits) (h : Profile ℝ) (u : Time) (x : ℤ) :=
  let m := stopped n (marks b) T
  stable (fun k => trunc realStep m.1 m.2 s T h k x (Ioo s u)) (h x)

lemma readPrior_meas (hn : Measurable N) (hb : Measurable B) (hh : Measurable H)
    {U : Ω → Time} (hu : Measurable U) (s T : Time) (x : ℤ) :
    Measurable fun ω => readPrior s T (N ω) (B ω) (H ω) (U ω) x := by
  have hm := (measurable_stopped T).comp (hn.prodMk (marks_meas.comp hb))
  refine stable_measurable (fun k => trunc_real_measurable hm.fst hm.snd hh s T k x
    (fun ω => Ioo s (U ω)) (fun p => ?_)) hh.eval
  exact (measurableSet_lt measurable_const (stamp_measurable hm.fst T p)).inter
    (measurableSet_lt (stamp_measurable hm.fst T p) hu)

open scoped Topology

lemma before_initial (hn : good n) (b : Bits) (h : Profile ℝ) (x : ℤ) (hu : u ≤ s) :
    leftLim (fun t => flow realStep n (marks b) s h t x) u = h x := by
  rcases eq_or_ne u 0 with hu'|hu'
  · rw [hu',leftLim_eq_of_isBot (show IsBot (0:Time) from fun _ => bot_le)]
    exact congrFun (flow_init reads_real hn.1 (marks b) h (show (0:Time) ≤ s from bot_le)) x
  have hne := nhdsLT_neBot_of_exists_lt ⟨0,lt_of_le_of_ne bot_le (Ne.symm hu')⟩
  apply leftLim_eq_of_tendsto
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact congrFun (flow_init reads_real hn.1 (marks b) h ((mem_Iio.mp ht).le.trans hu)) x

lemma readPrior_eq (hn : good n) (hut : u ≤ T) (b : Bits) (s : Time) (h : Profile ℝ)
    (x : ℤ) : readPrior s T n b h u x =
    leftLim (fun t => flow realStep n (marks b) s h t x) u := by
  have hy : Answer realStep n (marks b) s h x (Ioo s u)
      (leftLim (fun t => flow realStep n (marks b) s h t x) u) := by
    rcases lt_or_ge s u with hu | hu
    · exact left_answer reads_real hn (marks b) h hu x
    rw [before_initial hn b h x hu]
    exact .leaf (fun _ ht => (ht.1.not_ge (ht.2.le.trans hu)).elim)
  exact stable_eq _ (hy.stabilizes reads_real hn.1 (fun _ ht => ⟨ht.1,ht.2.le.trans hut⟩))

end TetrominoDeposition.Cell
