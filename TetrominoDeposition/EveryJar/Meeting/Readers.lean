/-
Le Chen. T:line-variance (c), L:jar-meeting. Book, Chapter 13. Read the selected path on raw
records.
-/
module

public import TetrominoDeposition.EveryJar.RepeatTarget
public import TetrominoDeposition.Graphical.Space
public import TetrominoDeposition.EveryJar.Meeting.Shares

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.EveryJar.Meeting

open Graphical Cell Cell.Retention

abbrev Draw := (JarHistory × JarHistory) × Bits

/-- Keep one version on all histories for the proposal and density comparisons. -/
structure Reader (t : Time) where
  trace : JarHistory → ℤ → List (Key × ℤ) × ℤ
  fiber : ∀ y p, MeasurableSet {O | trace O y = p}
  agrees : ∀ O, good O.1 → ∀ y, trace O y = jarSelected O.1 O.2 true t y

lemma has_reader (hr : JarParentReaders) (t : Time) : Nonempty (Reader t) := by
  obtain ⟨R, hm, he⟩ := hr t true
  exact ⟨fun O y => R (O,t,y), fun y p =>
    (measurable_id.prodMk measurable_const) (hm p),
    fun O hg y => he O.1 hg O.2 t le_rfl y⟩

lemma measurable_move (y : ℤ) : Measurable (jarMove y) := by
  have f : Measurable (shift y : Counts → Counts) :=
    Measurable.of_eval fun i => measurable_pi_apply (i+y)
  have g : Measurable (shiftMarks y) :=
    Measurable.of_eval fun p => measurable_pi_apply (p.1+y,p.2)
  exact (f.comp measurable_fst).prodMk (g.comp measurable_snd)

def miss (t : Time) (I : Set ℝ) : Set JarHistory :=
  {O | (jarValue O.1 O.2 true t 0 : ℝ) ∉ I}

lemma measurableSet_miss (t : Time) (I : Set ℝ) : MeasurableSet (miss t I) := by
  obtain ⟨f,hf,he⟩ := flow_causal reads_raise 0 t 0
  have h : Measurable fun O : JarHistory => jarValue O.1 O.2 true t 0 := by
    change Measurable fun O : JarHistory => flow raise O.1 O.2 0 0 t 0
    simp only [he]
    exact hf.comp ((measurable_stopped t).prodMk measurable_const)
  exact h (Set.to_countable {k : ℕ | (k : ℝ) ∉ I}).measurableSet

lemma move_miss {O : JarHistory} (hg : good O.1) (t : Time) (I : Set ℝ) (y : ℤ) :
    jarMove y O ∈ miss t I ↔ (jarValue O.1 O.2 true t y : ℝ) ∉ I := by
  have he := congrFun (translate_flow reads_raise hg O.2 y 0 0 t) 0
  change flow raise (shift y O.1) (shiftMarks y O.2) 0 0 t 0 =
    flow raise O.1 O.2 0 0 t (0+y) at he
  simp only [zero_add] at he
  simp only [miss, jarMove, mem_ofPred_eq, jarValue, ite_true, he]

namespace Reader

variable {t : Time} (R : Reader t)

def Z (O : JarHistory) (y : ℤ) := (R.trace O y).2

lemma measurable_Z : Measurable R.Z := by
  apply Measurable.of_eval
  intro y
  apply measurable_to_countable'
  intro x
  change MeasurableSet {O | R.Z O y = x}
  rw [show {O | R.Z O y = x} = ⋃ l, {O | R.trace O y = (l,x)} by
    ext O
    simp only [mem_ofPred_eq, mem_iUnion, Z]
    exact ⟨fun h => ⟨(R.trace O y).1, by rw [← h]⟩, fun ⟨_, h⟩ => congrArg Prod.snd h⟩]
  exact MeasurableSet.iUnion fun l => R.fiber y (l,x)

lemma Z_eq {O : JarHistory} (hg : good O.1) : R.Z O = jarAncestor O.1 O.2 true t := by
  funext y
  exact congrArg Prod.snd (R.agrees O hg y)

/-- Each descendant satisfying the translated test is counted once. -/
def mass (S : Set JarHistory) (O : JarHistory) : ℝ≥0∞ :=
  ∑' y, if R.Z O y = 0 then S.indicator (fun _ => (1 : ℝ≥0∞)) (jarMove y O) else 0

lemma measurable_mass {S : Set JarHistory} (hs : MeasurableSet S) : Measurable (R.mass S) :=
  Measurable.tsum fun y =>
    Measurable.ite (measurableSet_eq_fun R.measurable_Z.eval measurable_const)
      ((measurable_const.indicator hs).comp (measurable_move y)) measurable_const

lemma mass_eq (S : Set JarHistory) {O : JarHistory} (hg : good O.1) :
    R.mass S O = jarIncoming true t (S.indicator fun _ => 1) O := by
  rw [mass, R.Z_eq hg, jarIncoming]
  apply tsum_congr
  intro y
  by_cases h : y ∈ jarDescendants O.1 O.2 true t
  · rw [indicator_of_mem h, ite_eq_left (show jarAncestor O.1 O.2 true t y = 0 from h)]
  · rw [indicator_of_notMem h, ite_eq_right (show jarAncestor O.1 O.2 true t y ≠ 0 from h)]

def success (B : ℝ) (y : ℤ) : Set Draw :=
  {p | B < (jarRepeats p.1.1 p.1.2 p.2 t (R.trace p.1.1 y).1 : ℝ)}

lemma measurable_success (hr : JarRepeatReaders) (B : ℝ) (y : ℤ) :
    MeasurableSet (R.success B y) := by
  have h (l : List (Key × ℤ)) : MeasurableSet
      {p : Draw | B < (jarRepeats p.1.1 p.1.2 p.2 t l : ℝ)} :=
    (hr t).1 l (Set.to_countable {k : ℕ | B < (k : ℝ)}).measurableSet
  rw [show R.success B y = ⋃ q, {p : Draw | R.trace p.1.1 y = q} ∩
      {p : Draw | B < (jarRepeats p.1.1 p.1.2 p.2 t q.1 : ℝ)} by
    ext p
    simp [success]]
  exact MeasurableSet.iUnion fun q =>
    (measurable_fst.fst (R.fiber y q)).inter (h q.1)

def win (d : ℕ) (B : ℝ) (y : ℤ) (p : Draw) :=
  (R.success B y).indicator (fun q => share d (R.Z q.1.1) y) p

def wins (d : ℕ) (B : ℝ) (p : Draw) := ∑' y, R.win d B y p

lemma measurable_win (hr : JarRepeatReaders) (d : ℕ) (B : ℝ) (y : ℤ) :
    Measurable (R.win d B y) :=
  ((measurable_share d y).comp (R.measurable_Z.comp measurable_fst.fst)).indicator
    (R.measurable_success hr B y)

lemma measurable_wins (hr : JarRepeatReaders) (d : ℕ) (B : ℝ) :
    Measurable (R.wins d B) := Measurable.tsum (R.measurable_win hr d B)

end Reader

end TetrominoDeposition.EveryJar.Meeting
