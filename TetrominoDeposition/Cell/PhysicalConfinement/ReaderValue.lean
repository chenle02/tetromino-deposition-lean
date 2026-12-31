/-
Le Chen. A countable reader for all free outputs with an explicit floor. Book, Chapter
16 (E:tt-strip, E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.ReaderGeometry
public import TetrominoDeposition.Cell.AvoidExterior

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical Chord

namespace Reader

variable {t : Time} {z v b ζ K : ℝ}

lemma word_meas {q : Counts × Bits → Time} (hq : Measurable q)
    (top : Bool) (y : ℤ) (l : List ℤ) :
    MeasurableSet {x : Counts × Bits |
      avoidIndex (excluded t z b ζ) x.1 x.2 t top (q x) y l} := by
  induction l generalizing top q y with
  | nil =>
    simp only [avoidIndex]
    exact (span_meas measurable_const hq).inter
      (test_forall fun i => (avoid_at_meas t top y i hq).compl)
  | cons c l ih =>
    simp only [avoidIndex]
    have ma (i : ℕ) : Measurable fun x : Counts × Bits => arrival x.1 y t i :=
      (measurable_arrival y t i).comp measurable_fst
    have mb (i : ℕ) : MeasurableSet {x : Counts × Bits | c ∈ readers (cell (x.2 (y,i)))} :=
      (show Measurable (fun x : Counts × Bits => x.2 (y,i)) from measurable_snd.eval)
        (t:={b : Bool | c ∈ readers (cell b)}) (Set.to_countable _).measurableSet
    exact test_exists fun i => (avoid_at_meas t top y i hq).inter
      ((test_forall fun j => test_imp (avoid_at_meas t top y j hq)
        (measurableSet_le (ma j) (ma i))).inter ((mb i).inter
        ((span_meas (ma i) hq).inter (ih (ma i) false (y+c)))))

open scoped Classical in
/-- The second argument codes a word by its output and launch choices.
Unsuccessful searches and the empty family leave the floor in place. -/
def candidate (t : Time) (z v b ζ K : ℝ) (X : Counts × Bits) (j : ℤ × List ℤ) :=
  if avoidIndex (excluded t z b ζ) X.1 X.2 t true t j.1 j.2 then
    max (-K) (((j.2.count 0 : ℝ) - t * v) / b)
  else -K

def value (t : Time) (z v b ζ K : ℝ) (X : Counts × Bits) :=
  ⨆ j, candidate t z v b ζ K X j

lemma value_meas : Measurable (value t z v b ζ K) := by
  unfold value candidate
  exact Measurable.iSup fun j =>
    Measurable.ite (word_meas measurable_const true _ _) measurable_const measurable_const

lemma value_same {X Y : Counts × Bits} (hx : good X.1) (hy : good Y.1)
    (he : sameExterior t (excluded t z b ζ) X Y) :
    value t z v b ζ K X = value t z v b ζ K Y := by
  classical
  unfold value
  refine iSup_congr fun j => ?_
  unfold candidate
  refine if_congr ?_ rfl rfl
  rw [avoid_index_iff hx.1 le_rfl,avoid_index_iff hy.1 le_rfl]
  exact ⟨exterior_avoid he le_rfl,exterior_avoid he.symm le_rfl⟩

end Reader

end TetrominoDeposition.Cell.PhysicalConfinement
