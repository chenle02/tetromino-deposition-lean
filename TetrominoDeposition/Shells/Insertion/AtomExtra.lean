/-
Le Chen. S6 insertion. Measurable additions with a fresh output for every input. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Insertion.AtomDrop

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

variable {b : Band} {x y : Code}

def OrderedPair (b : Band) (w : Code × Code) : Prop :=
  Proper b w.1 ∧ Proper b w.2 ∧ Extends w.1 w.2

lemma pair_meas (b : Band) : MeasurableSet {w | OrderedPair b w} := by
  have h : {w | OrderedPair b w} = {w : Code × Code | Proper b w.1 ∧ Proper b w.2 ∧
      ∀ p, bits b w.1 p ≤ bits b w.2 p} := by
    ext w
    simp only [mem_ofPred_eq,OrderedPair]
    exact and_congr_right fun hx => and_congr_right fun hy => (bits_le hx hy).symm
  rw [h]
  refine ((proper_meas b).preimage measurable_fst).inter
    (((proper_meas b).preimage measurable_snd).inter (Graphical.test_forall fun p => ?_))
  have hm := (Set.to_countable {a : Bool × Bool | a.1 ≤ a.2}).measurableSet
  exact hm.preimage ((((bits_meas b).comp measurable_fst).eval (a := p)).prodMk
    (((bits_meas b).comp measurable_snd).eval (a := p)))

open scoped Classical in
def extras (b : Band) (x y : Code) :=
  if OrderedPair b (x,y) then delta b x y else emptyCode

lemma extras_meas (b : Band) : Measurable (uncurry (extras b)) := by
  classical
  exact Measurable.ite (pair_meas b) (delta_meas b) measurable_const

lemma extras_fresh (b : Band) (x y : Code) : Fresh b x (extras b x y) := by
  classical
  unfold extras
  split
  · rename_i h
    obtain ⟨hx,hy,he⟩ := h
    obtain ⟨hd,ht⟩ := delta_exact (x := x) hy
    refine ⟨hd,fun hn => (hn hx).elim,?_⟩
    intro t z w hz hw
    obtain ⟨hw,hn⟩ := (ht _ _).mp hw
    exact hn ((proper_tag hy (he _ _ hz) hw) ▸ hz)
  · exact ⟨proper_empty _,fun _ => rfl,fun _ _ _ _ ⟨_,hi,_⟩ => Nat.not_lt_zero _ hi⟩

lemma fuse_extras (h : OrderedPair b (x,y)) : fuse b x (extras b x y) = y := by
  classical
  rw [extras,ite_eq_left h]
  apply fuse_eq h.2.1
  intro t z
  rw [(delta_exact (x := x) h.2.1).2]
  have he := h.2.2 t z
  tauto

end TetrominoDeposition.Shells.Insertion
