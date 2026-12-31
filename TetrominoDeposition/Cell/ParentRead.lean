/-
Le Chen. Reading shared parent paths and transforming the input. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.ReadPrior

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

lemma move_meas {E D : Ω → Bool} (he : Measurable E) (hd : Measurable D)
    (hh : Measurable H) (stay : Bool) :
    Measurable fun ω => bestMove (E ω) stay (D ω) (H ω) := by
  let i := fun ω => if D ω = true then (1:ℤ) else -1
  have hm : Measurable i :=
    Measurable.ite (hd (measurableSet_singleton true)) measurable_const measurable_const
  have ha : Measurable fun ω => H ω 0 + 1 := hh.eval.add_const _
  have hi : Measurable fun ω => H ω (i ω) :=
    (measurable_from_prod_countable_left (f:=fun p : Profile ℝ × ℤ => p.1 p.2)
      fun _ => measurable_pi_apply _).comp (hh.prodMk hm)
  have hj : Measurable fun ω => H ω (-i ω) :=
    (measurable_from_prod_countable_left (f:=fun p : Profile ℝ × ℤ => p.1 p.2)
      fun _ => measurable_pi_apply _).comp (hh.prodMk hm.neg)
  refine Measurable.ite (he (measurableSet_singleton true)) ?_ measurable_const
  refine Measurable.ite ((test_const (stay = true)).inter
    ((measurableSet_le hi ha).inter (measurableSet_le hj ha))) measurable_const ?_
  refine Measurable.ite ((measurableSet_le ha hi).inter (measurableSet_le hj hi)) hm ?_
  exact Measurable.ite (measurableSet_le hj ha) measurable_const hm.neg

abbrev ParentInput := Counts × Bits × Profile ℝ × Bits

def readChoices (s T : Time) (stay : Bool) (p : ParentInput) : Parents :=
  fun i => bestMove (p.2.1 i) stay (p.2.2.2 i) (fun c =>
    readPrior s T p.1 p.2.1 p.2.2.1 (arrival p.1 i.1 T i.2) (i.1+c))

lemma readChoices_meas (s T : Time) (stay : Bool) : Measurable (readChoices s T stay) :=
  Measurable.of_eval fun i => move_meas measurable_snd.fst.eval measurable_snd.snd.snd.eval
    (Measurable.of_eval fun c => readPrior_meas measurable_fst measurable_snd.fst
      measurable_snd.snd.fst ((measurable_arrival i.1 T i.2).comp measurable_fst)
      s T (i.1+c)) stay

lemma readChoices_eq (hn : good n) (b : Bits) (s T : Time)
    (h : Profile ℝ) (stay : Bool) (R : Bits) :
    readChoices s T stay (n,b,h,R) = bestParents n b s T h stay R := by
  funext i
  simp only [readChoices,bestParents,readPrior_eq hn (arrival_horizon n i.1 T i.2)]

end TetrominoDeposition.Cell
