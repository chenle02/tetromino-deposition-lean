/-
Le Chen. Measurability of testing a specified list of predecessor offsets. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalScanIff

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {A : Ω → Bits}
  {W : Ω → Set Time} {t : Time}

lemma row_meas (hn : Measurable N) (y : ℤ)
    (hw : ∀ i : ℤ, ∀ j, MeasurableSet {ω | arrival (N ω) i t j ∈ W ω}) (j : ℕ) :
    MeasurableSet {ω | inRow (N ω) t y (W ω) j} :=
  (measurableSet_lt measurable_const hn.eval.eval).inter (hw y j)

lemma last_row_meas (hn : Measurable N) (y : ℤ)
    (hw : ∀ i : ℤ, ∀ j, MeasurableSet {ω | arrival (N ω) i t j ∈ W ω}) (j : ℕ) :
    MeasurableSet {ω | latestRow (N ω) t y (W ω) j} :=
  (row_meas hn y hw j).inter (test_forall fun k =>
    test_imp (row_meas hn y hw k)
      (measurableSet_le (stamp_measurable hn t (y,k)) (stamp_measurable hn t (y,j))))

lemma scan_meas (hn : Measurable N) (hb : Measurable A) (y : ℤ)
    (hw : ∀ i : ℤ, ∀ j, MeasurableSet {ω | arrival (N ω) i t j ∈ W ω})
    (cs : List ℤ) (x q : ℤ) : MeasurableSet {ω | scan (N ω) (A ω) t y (W ω) cs x q} := by
  induction cs generalizing y W q with
  | nil =>
    simp only [scan]
    exact (test_const _).inter ((test_const _).inter
      (test_forall fun j => (row_meas hn y hw j).compl))
  | cons a l ih =>
    simp only [scan]
    apply test_exists
    intro j
    rw [ofPred_and]
    refine (last_row_meas hn y hw j).inter ?_
    let V := fun ω => Ioo 0 (arrival (N ω) y t j)
    have hv (i : ℤ) (k : ℕ) : MeasurableSet {ω | arrival (N ω) i t k ∈ V ω} :=
      (measurableSet_lt measurable_const (stamp_measurable hn t (i,k))).inter
        (measurableSet_lt (stamp_measurable hn t (i,k)) (stamp_measurable hn t (y,j)))
    let test := fun ω (e : Bool) => a ∈ readers (cell e) ∧
      scan (N ω) (A ω) t (y+a) (V ω) l x (q - weight (cell e) 0 a)
    have he : {ω | test ω (A ω (y,j))} = {ω | ∃ e, A ω (y,j) = e ∧ test ω e} := by
      ext ω
      simp
    change MeasurableSet {ω | test ω (A ω (y,j))}
    rw [he]
    exact test_exists fun e => (measurableSet_eq_fun hb.eval measurable_const).inter
      ((test_const _).inter (ih (y+a) hv _))

end TetrominoDeposition.Endgame
