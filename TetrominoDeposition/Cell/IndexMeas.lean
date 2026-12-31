/-
Le Chen. Reading shared parent paths and transforming the input. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.IndexedWord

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

lemma index_meas (hn : Measurable N)
    (hw : ∀ y i, MeasurableSet {ω | arrival (N ω) y T i ∈ W ω}) (y : ℤ) (i : ℕ) :
    MeasurableSet {ω | atIndex (N ω) T (W ω) y i} :=
  (measurableSet_lt measurable_const hn.eval.eval).inter (hw y i)

lemma indexed_meas (hn : Measurable N) (hc : Measurable F)
    (hw : ∀ y i, MeasurableSet {ω | arrival (N ω) y T i ∈ W ω})
    (y : ℤ) (l : List ℤ) :
    MeasurableSet {ω | indexedPath (N ω) (F ω) T (W ω) y l} := by
  induction l generalizing W y with
  | nil =>
    simp only [indexedPath]
    exact test_forall fun i => (index_meas hn hw y i).compl
  | cons c l ih =>
    simp only [indexedPath]
    have ma (x : ℤ) (i : ℕ) := (measurable_arrival x T i).comp hn
    have me (i : ℕ) : MeasurableSet {ω | c = F ω (y,i)} :=
      measurableSet_eq_fun measurable_const hc.eval
    refine test_exists fun i => (index_meas hn hw y i).inter
      ((test_forall fun j => test_imp (index_meas hn hw y j)
        (measurableSet_le (ma y j) (ma y i))).inter
      ((me i).inter (ih (W:=fun ω => W ω ∩ Iio (arrival (N ω) y T i)) ?_ (y+c))))
    exact fun x j => (hw x j).inter (measurableSet_lt (ma x j) (ma y i))

end TetrominoDeposition.Cell
