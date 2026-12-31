/-
Le Chen. S:jar-parent. Read the entire keyed list and its origin,
jointly in the input, time and terminal, on a fixed bounded horizon.
-/
module

public import TetrominoDeposition.EveryJar.Ancestry.ReadersPrior

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.EveryJar.Ancestry

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Marks}
  {T : Time} {n : Counts}

/-- A finite test using the stabilized heights, even at a random interior cut. -/
def query (n : Counts) (b : Marks) (T : Time) :
    ℤ → Set Time → List (Key × ℤ) → ℤ → Prop
  | y, w, [], x => x = y ∧ ∀ p, ¬visible n b T y w p
  | y, w, (p,c) :: l, x =>
    latest n b T y w p ∧
      (c ∈ readers (b p) ∧ c = jarOffset (b p) (shift p.1 (prior n b T (stamp n T p)))) ∧
      query n b T (p.1+c) (Ioo 0 (stamp n T p)) l x

lemma query_iff (hn : good n) (b : Marks) (T : Time) (y : ℤ)
    (w : Set Time) (l : List (Key × ℤ)) (x : ℤ) :
    query n b T y w l x ↔ jarTrace n b T y w l x := by
  induction l generalizing y w with
  | nil => simp only [query, jarTrace]
  | cons z l ih =>
    obtain ⟨p,c⟩ := z
    have hu : stamp n T p ≤ T := arrival_horizon n p.1 T p.2
    simp only [query, jarTrace, prior_eq hn b hu, ih, and_assoc]

lemma query_test (hn : Measurable N) (hb : Measurable B) (y : ℤ)
    (W : Ω → Set Time) (hw : ∀ p, MeasurableSet {ω | stamp (N ω) T p ∈ W ω})
    (l : List (Key × ℤ)) (x : ℤ) :
    MeasurableSet {ω | query (N ω) (B ω) T y (W ω) l x} := by
  induction l generalizing y W with
  | nil =>
    simp only [query]
    exact (test_const (x = y)).inter (test_forall fun p =>
      (visible_measurable hn hb hw y p).compl)
  | cons z l ih =>
    obtain ⟨p,c⟩ := z
    simp only [query]
    refine (latest_measurable hn hb hw y p).inter ((choice_test hn hb T p c).inter
      (ih (p.1+c) (fun ω => Ioo 0 (stamp (N ω) T p)) fun q => ?_))
    exact (measurableSet_lt measurable_const (stamp_measurable hn T q)).inter
      (measurableSet_lt (stamp_measurable hn T q) (stamp_measurable hn T p))

/-- Countable tests suffice to select the list without measuring the set of
good counts. The default value never enters on that set. -/
theorem parentReaders : JarParentReaders := by
  intro T e
  let test := fun (z : (Counts × Marks) × Time × ℤ) (p : List (Key × ℤ) × ℤ) =>
    query z.1.1 z.1.2 T z.2.2 (jarWindow e z.2.1) p.1 p.2
  let R := fun z => pick (test z) id ([], 0)
  refine ⟨R, ?_, ?_⟩
  · let _ : MeasurableSpace (List (Key × ℤ) × ℤ) := ⊤
    have hm : Measurable R := by
      refine measurable_pick (p := test) (f := fun _ => id)
        (a := fun _ => ([], 0)) (fun p => ?_) (fun _ => measurable_const) measurable_const
      have hy : MeasurableSet {z : (Counts × Marks) × Time × ℤ | ∃ y : ℤ,
          z.2.2 = y ∧ query z.1.1 z.1.2 T y (jarWindow e z.2.1) p.1 p.2} := by
        refine test_exists fun y => (measurable_snd.snd (measurableSet_singleton y)).inter
          (query_test measurable_fst.fst measurable_fst.snd y
            (fun z => jarWindow e z.2.1) (T := T) (fun q => ?_) p.1 p.2)
        have hq := stamp_measurable (N := fun z : (Counts × Marks) × Time × ℤ => z.1.1)
          measurable_fst.fst T q
        cases e
        · exact (measurableSet_lt measurable_const hq).inter
            (measurableSet_lt hq measurable_snd.fst)
        · exact (measurableSet_lt measurable_const hq).inter
            (measurableSet_le hq measurable_snd.fst)
      simpa only [exists_eq_left', test] using hy
    exact fun p => hm (show MeasurableSet {p} from trivial)
  · intro n hn b t ht y
    have he (p : List (Key × ℤ) × ℤ) :
        test ((n,b),t,y) p ↔ p = jarSelected n b e t y :=
      (query_iff hn b T y (jarWindow e t) p.1 p.2).trans
        (trace_iff_selected hn b e ht y p.1 p.2)
    exact pick_eq id ([],0) (show uniqueAt (test ((n,b),t,y)) (jarSelected n b e t y)
      from ⟨(he _).mpr rfl, fun p hp => (he p).mp hp⟩)

end TetrominoDeposition.EveryJar.Ancestry
