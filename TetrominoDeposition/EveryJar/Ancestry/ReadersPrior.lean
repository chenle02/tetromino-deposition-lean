/-
Le Chen. S:jar-parent. Tests at a random stamp within a fixed
horizon. Use the open-window search for the pre-launch profile.
-/
module

public import TetrominoDeposition.EveryJar.Ancestry.Trace

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Function Set

namespace TetrominoDeposition.EveryJar.Ancestry

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Marks}
  {T : Time} {n : Counts}

/-- Stabilize the finite searches with the same outer horizon as the keys. -/
def prior (n : Counts) (b : Marks) (T u : Time) (x : ℤ) : ℕ :=
  let m := stopped n b T
  stable (fun k => trunc raise m.1 m.2 0 T 0 k x (Ioo 0 u)) 0

lemma prior_meas (hn : Measurable N) (hb : Measurable B) {U : Ω → Time}
    (hu : Measurable U) (T : Time) (x : ℤ) :
    Measurable fun ω => prior (N ω) (B ω) T (U ω) x := by
  have hm := (measurable_stopped T).comp (hn.prodMk hb)
  refine measurable_stable (fun k =>
    trunc_measurable reads_raise hm.fst hm.snd (H := fun _ => 0) measurable_const
      0 T k x (fun ω => Ioo 0 (U ω)) (fun p => ?_)) measurable_const
  exact (measurableSet_lt measurable_const (stamp_measurable hm.fst T p)).inter
    (measurableSet_lt (stamp_measurable hm.fst T p) hu)

lemma prior_eq (hn : good n) (b : Marks) {u : Time} (hu : u ≤ T) :
    prior n b T u = jarValue n b false u := by
  funext x
  have hy : Answer raise n b 0 0 x (Ioo 0 u) (jarValue n b false u x) :=
    value_answer hn b false u x
  exact stable_eq _ (hy.stabilizes reads_raise hn.1 fun _ hv => ⟨hv.1, hv.2.le.trans hu⟩)

/-- The leftmost tie convention uses only the finite vector of readers. -/
lemma offset_congr {g : Mark} {h h' : Profile ℕ} (he : ∀ i ∈ readers g, h i = h' i) :
    jarOffset g h = jarOffset g h' := by
  let first := fun W : Finset ℤ => if hW : W.Nonempty then W.min' hW else 0
  refine congrArg first (show (readers g).filter (fun c => jarScore g h c = (landing g h : ℤ)) =
      (readers g).filter (fun c => jarScore g h' c = (landing g h' : ℤ)) from ?_)
  refine Finset.filter_congr fun c hc => ?_
  simp only [jarScore, he c hc, landing_eq he]

lemma offset_meas (g : Mark) : Measurable (jarOffset g) := by
  let project := fun h : Profile ℕ => fun i : readers g => h i
  let fill := fun y : readers g → ℕ => fun i : ℤ =>
    if hi : i ∈ readers g then y ⟨i, hi⟩ else 0
  have hm : Measurable project := Measurable.of_eval fun _ => measurable_pi_apply _
  have he : jarOffset g = (fun y => jarOffset g (fill y)) ∘ project := by
    funext h
    apply offset_congr
    intro i hi
    simp only [fill, project, dite_eq_left hi]
  rw [he]
  exact (measurable_of_countable _).comp hm

lemma choice_test (hn : Measurable N) (hb : Measurable B) (T : Time) (p : Key) (c : ℤ) :
    MeasurableSet {ω | c ∈ readers (B ω p) ∧ c = jarOffset (B ω p)
      (shift p.1 (prior (N ω) (B ω) T (stamp (N ω) T p)))} := by
  let V := fun ω => shift p.1 (prior (N ω) (B ω) T (stamp (N ω) T p))
  have hm : Measurable V :=
    Measurable.of_eval fun i => prior_meas hn hb (stamp_measurable hn T p) T (i+p.1)
  have hg : Measurable fun ω => B ω p := hb.eval
  have ht : MeasurableSet {ω | ∃ g : Mark,
      B ω p = g ∧ c ∈ readers g ∧ c = jarOffset g (V ω)} :=
    test_exists fun g => (hg (measurableSet_singleton g)).inter
      ((test_const (c ∈ readers g)).inter (measurableSet_eq_fun measurable_const
        ((offset_meas g).comp hm)))
  simpa only [exists_eq_left', V] using ht

end TetrominoDeposition.EveryJar.Ancestry
