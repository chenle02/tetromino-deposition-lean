module

public import TetrominoDeposition.Cell.StreamsTarget
public import TetrominoDeposition.Cell.SplitPrefix

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Project either component of an increment pair. -/
def pick (e : Bool) (q : ℕ × ℕ) := if e then q.1 else q.2

def tally (e : Bool) (b : ℕ → Bool) (k : ℕ) := pick e (splitCount b 0 k)

lemma tally_step (e : Bool) (b : ℕ → Bool) (k : ℕ) :
    tally e b (k+1) = tally e b k + if b k = e then 1 else 0 := by
  unfold tally
  rw [split_append]
  cases e <;> cases he : b k <;> simp [pick, splitCount, hits, Finset.filter_singleton, he]

lemma tally_mono (e : Bool) (b : ℕ → Bool) : Monotone (tally e b) :=
  monotone_nat_of_le_succ fun k => by rw [tally_step]; exact Nat.le_add_right _ _

lemma tally_measurable (e : Bool) :
    Measurable (fun p : ℕ × (ℕ → Bool) => tally e p.2 p.1) :=
  measurable_from_prod_countable_right fun k =>
    (measurable_of_countable (pick e)).comp (split_measurable 0 k)

lemma stream_repr (e : Bool) (n : Counts) (b : Bits) (i : ℤ) :
    stream e n b i = tally e (fun k => b (i,k)) ∘ n i := rfl

lemma stream_measurable (e : Bool) :
    Measurable (fun p : Counts × Bits => stream e p.1 p.2) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun t => ?_
  exact (tally_measurable e).comp
    ((show Measurable (fun p : Counts × Bits => p.1 i t) from measurable_fst.eval.eval).prodMk
      (Measurable.of_eval fun k =>
        (measurable_pi_apply (i,k)).comp measurable_snd))

end TetrominoDeposition.Cell
