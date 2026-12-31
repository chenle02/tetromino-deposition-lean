/-
Le Chen. S6 insertion. Subtracting the old atoms retains the times and both marks. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.AtomJoin

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

open Graphical (test_const test_exists)

variable {b : Band} {x y : Code}

open scoped Classical in
def missing (b : Band) (x y : Code) (p : Probe) : Bool :=
  if p.valid b ∧ ∃ i < y.1, (y.2 i).1 ∈ Ioc (p.1:ℝ) (p.2.1:ℝ) ∧
    (y.2 i).2 = p.2.2 ∧ ¬ Holds x (y.2 i).1 (y.2 i).2 then true else false

lemma missing_meas (b : Band) : Measurable (uncurry (missing b)) := by
  classical
  have hx (i : ℕ) : MeasurableSet {w : Code × Code |
      Holds w.1 (w.2.2 i).1 (w.2.2 i).2} := by
    simp only [Prod.mk.eta,Holds]
    exact test_exists fun j => (measurableSet_lt measurable_const measurable_fst.fst).inter
      (measurableSet_eq_fun ((read_point_meas j).comp measurable_fst)
        ((read_point_meas i).comp measurable_snd))
  refine Measurable.of_eval fun p => Measurable.ite ?_ measurable_const measurable_const
  exact (test_const (p.valid b)).inter (test_exists fun i =>
    (measurableSet_lt measurable_const measurable_snd.fst).inter
      ((measurableSet_Ioc.preimage ((read_point_meas i).comp measurable_snd).fst).inter
        ((measurableSet_eq_fun ((read_point_meas i).comp measurable_snd).snd
          measurable_const).inter (hx i).compl)))

def delta (b : Band) (x y : Code) := decode b (missing b x y)

lemma delta_meas (b : Band) : Measurable (uncurry (delta b)) :=
  (decode_meas b).comp (missing_meas b)

lemma delta_exact (hy : Proper b y) :
    Proper b (delta b x y) ∧
      ∀ t z, Holds (delta b x y) t z ↔ Holds y t z ∧ ¬ Holds x t z := by
  let P := fun t z => Holds y t z ∧ ¬ Holds x t z
  have ht : {t | ∃ z, P t z}.Finite := (times_finite y).subset
    fun _ ⟨z,hz⟩ => ⟨z,hz.1⟩
  obtain ⟨d,hd,he⟩ := code_exists b P ht (fun _ _ _ h k => proper_tag hy h.1 k.1)
    (fun _ _ h => proper_holds hy h.1)
  have hk : missing b x y = bits b d := by
    classical
    funext p
    apply Bool.eq_iff_iff.mpr
    rw [missing,probe_yes,bits_true]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨i,hi,ht,hz,hn⟩
      refine ⟨_,ht,(he _ _).mpr ?_⟩
      rw [← hz]
      exact ⟨⟨i,hi,rfl⟩,hn⟩
    · rintro ⟨t,ht,hd'⟩
      obtain ⟨⟨i,hi,hp⟩,hn⟩ := (he _ _).mp hd'
      exact ⟨i,hi,by rw [hp]; exact ht,congrArg Prod.snd hp,by rw [hp]; exact hn⟩
  rw [delta,hk,decode_bits hd]
  exact ⟨hd,he⟩

end TetrominoDeposition.Shells.Insertion
