/-
Le Chen. A countable code of the histories under every option at the cut, with end layers
that depend on the point. It extends the code of S2 (`Diameter.Read`), which has ordinary
clocks and fixed end layers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Read
public import TetrominoDeposition.Shells.Diameter.ReadMeas

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Diameter
open Cell (AxisZ Tag)
open Graphical (test_exists test_forall test_const test_imp)

/-- A launch of the clocks, or one of the two steps at the cut. -/
abbrev Code := Occurrence ⊕ Bool

namespace Code

def act (o : ZeroOption) : Code → AxisZ → Prop
  | .inl j, X => j.active X
  | .inr false, _ => ∃ i s, o = some (some i, s)
  | .inr true, _ => ∃ s, o = some (s, true)

def pre : Code → AxisZ → Layer
  | .inl j, X => before (j.stamp X)
  | .inr false, _ => before 0
  | .inr true, _ => between

def post : Code → AxisZ → Layer
  | .inl j, X => after (j.stamp X)
  | .inr false, _ => between
  | .inr true, _ => after 0

def tag (o : ZeroOption) : Code → Option Tag
  | .inl j => some j.tag
  | .inr false => (o.bind Prod.fst).map fun i => (i, true)
  | .inr true => none

def ok (o : ZeroOption) : Code → ℤ → Prop
  | .inl j, i => j.tag.1 = i
  | .inr false, i => o.bind Prod.fst = some i
  | .inr true, _ => True

end Code

lemma required_iff {X : AxisZ} (hX : RegularAxis X) {o : ZeroOption} {i : ℤ} {a b : Layer}
    {z : Option Tag} : Required X o i a b z ↔
      ∃ j : Code, j.act o X ∧ j.ok o i ∧ a = j.pre X ∧ b = j.post X ∧ z = j.tag o := by
  constructor
  · rintro (⟨t, e, ht, rfl, rfl, rfl⟩ | ⟨s, rfl, rfl, rfl, rfl⟩ | ⟨s, rfl, rfl, rfl, rfl⟩)
    · obtain ⟨j, hj, hs, he⟩ := occurrence_of_launch hX ht
      exact ⟨.inl j, hj, by simp [Code.ok, he], by simp [Code.pre, hs], by simp [Code.post, hs],
        by simp [Code.tag, he]⟩
    · exact ⟨.inr false, ⟨i, s, rfl⟩, rfl, rfl, rfl, rfl⟩
    · exact ⟨.inr true, ⟨s, rfl⟩, trivial, rfl, rfl, rfl⟩
  · rintro ⟨j | j, h1, h2, rfl, rfl, rfl⟩
    · obtain rfl : j.tag.1 = i := h2
      exact .inl ⟨_, j.tag.2, j.launch hX h1, rfl, rfl, rfl⟩
    · cases j
      · obtain ⟨k, s, rfl⟩ := h1
        obtain rfl : k = i := Option.some.inj h2
        exact .inr (.inl ⟨s, rfl, rfl, rfl, rfl⟩)
      · obtain ⟨s, rfl⟩ := h1
        exact .inr (.inr ⟨s, rfl, rfl, rfl, rfl⟩)

abbrev Move := Code × ℤ
abbrev Text := ℤ × List Move

def decide' (o : ZeroOption) (X : AxisZ) (e : Move) : Decision := ⟨e.1.post X, e.1.tag o, e.2⟩

/-- The history written by a text, from the layer a to the layer b. -/
def written (o : ZeroOption) (a b : Layer) (i : Text) (X : AxisZ) : History :=
  ⟨a, b, i.1, i.2.map (decide' o X)⟩

/-- Validity with the codes in place of all layers. -/
def Correct (o : ZeroOption) (p : History) (X : AxisZ) : Prop :=
  IsLayer o p.first ∧ IsLayer o p.last ∧ p.first ≤ p.last ∧
  p.steps.Pairwise (fun d e => d.post < e.post) ∧
  (∀ d ∈ p.steps, d.Allowed ∧ d.post ≤ p.last ∧ ∃ j : Code, p.first ≤ j.pre X ∧
    j.act o X ∧ j.ok o (p.site (j.pre X)) ∧ d.post = j.post X ∧ d.tag = j.tag o) ∧
  ∀ j : Code, p.first ≤ j.pre X → j.post X ≤ p.last → j.act o X → j.ok o (p.site (j.pre X)) →
    ∃ d ∈ p.steps, d.post = j.post X ∧ d.tag = j.tag o

lemma correct_iff {o : ZeroOption} {p : History} {X : AxisZ} (hX : RegularAxis X) :
    Correct o p X ↔ p.Valid X o := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr ?_ ?_
  · refine forall_congr' fun d => forall_congr' fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨j, h1, h2, h3, h4, h5⟩
      exact ⟨_, h1, (required_iff hX).2 ⟨j, h2, h3, rfl, h4, h5⟩⟩
    · rintro ⟨a, h1, h2⟩
      obtain ⟨j, h3, h4, rfl, h5, h6⟩ := (required_iff hX).1 h2
      exact ⟨j, h1, h3, h4, h5, h6⟩
  · refine ⟨fun h a b z h1 h2 h3 => ?_, fun h j h1 h2 h3 h4 =>
      h _ _ _ h1 h2 ((required_iff hX).2 ⟨j, h3, h4, rfl, rfl, rfl⟩)⟩
    obtain ⟨j, h4, h5, rfl, rfl, rfl⟩ := (required_iff hX).1 h3
    exact h j h1 h2 h4 h5

private lemma texts {o : ZeroOption} {X : AxisZ} (l : List Decision)
    (h : ∀ d ∈ l, ∃ j : Code, d.post = j.post X ∧ d.tag = j.tag o) :
    ∃ s : List Move, s.map (decide' o X) = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons d l ih =>
    obtain ⟨j, hp, ht⟩ := h d List.mem_cons_self
    obtain ⟨s, hs⟩ := ih fun e he => h e (List.mem_cons_of_mem _ he)
    refine ⟨(j, d.move) :: s, ?_⟩
    rw [List.map_cons, hs]
    cases d
    simp only [decide', ← hp, ← ht]

/-- Every history across the two layers is written by a text. -/
theorem across_iff {o : ZeroOption} {p : History} {X : AxisZ} {a b : Layer}
    (hX : RegularAxis X) :
    p.Across X o a b ↔ ∃ i, Correct o (written o a b i X) X ∧ written o a b i X = p := by
  constructor
  · rintro ⟨hp, rfl, rfl⟩
    have h := (correct_iff hX).2 hp
    obtain ⟨s, hs⟩ := texts (X := X) (o := o) p.steps fun d hd => by
      obtain ⟨_, _, j, _, _, _, h1, h2⟩ := h.2.2.2.2.1 d hd
      exact ⟨j, h1, h2⟩
    have he : written o p.first p.last (p.start, s) X = p := by simp only [written, hs]
    exact ⟨(p.start, s), by rw [he]; exact h, he⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(correct_iff hX).1 hi, rfl, rfl⟩

/-! ### Measurability along a measurable axis and measurable end layers -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A measurable layer. -/
def Laid (c : Ω → Layer) : Prop :=
  Measurable (fun ω => time (c ω)) ∧ Measurable (fun ω => (ofLex (c ω)).2)

namespace Laid

variable {a b : Ω → Layer}

lemma const (a : Layer) : Laid fun _ : Ω => a := ⟨measurable_const, measurable_const⟩
lemma before {t : Ω → ℝ} (h : Measurable t) : Laid fun ω => before (t ω) := ⟨h, measurable_const⟩
lemma after {t : Ω → ℝ} (h : Measurable t) : Laid fun ω => after (t ω) := ⟨h, measurable_const⟩

lemma le (ha : Laid a) (hb : Laid b) : MeasurableSet {ω | a ω ≤ b ω} := by
  simp only [Prod.Lex.le_iff, ofPred_or, ofPred_and]
  exact (measurableSet_lt ha.1 hb.1).union
    ((measurableSet_eq_fun ha.1 hb.1).inter (measurableSet_le ha.2 hb.2))

lemma lt (ha : Laid a) (hb : Laid b) : MeasurableSet {ω | a ω < b ω} := by
  simp only [Prod.Lex.lt_iff, ofPred_or, ofPred_and]
  exact (measurableSet_lt ha.1 hb.1).union
    ((measurableSet_eq_fun ha.1 hb.1).inter (measurableSet_lt ha.2 hb.2))

lemma eq (ha : Laid a) (hb : Laid b) : MeasurableSet {ω | a ω = b ω} := by
  simp only [le_antisymm_iff, ofPred_and]
  exact (ha.le hb).inter (hb.le ha)

lemma isLayer (ha : Laid a) (o : ZeroOption) : MeasurableSet {ω | IsLayer o (a ω)} :=
  (ha.eq (before ha.1)).union ((ha.eq (after ha.1)).union
    ((test_const (o ≠ none)).inter (ha.eq (const between))))

end Laid

variable {X : Ω → AxisZ} {a b c : Ω → Layer}

lemma pre_laid (hX : Measurable X) (j : Code) : Laid fun ω => j.pre (X ω) := by
  rcases j with j | _ | _
  · exact Laid.before (j.stamp_meas.comp hX)
  · exact Laid.const _
  · exact Laid.const _

lemma post_laid (hX : Measurable X) (j : Code) : Laid fun ω => j.post (X ω) := by
  rcases j with j | _ | _
  · exact Laid.after (j.stamp_meas.comp hX)
  · exact Laid.const _
  · exact Laid.const _

lemma act_test (hX : Measurable X) (o : ZeroOption) (j : Code) :
    MeasurableSet {ω | j.act o (X ω)} := by
  rcases j with j | _ | _
  · exact j.active_meas.preimage hX
  · exact test_const _
  · exact test_const _

private lemma length_test (hX : Measurable X) (o : ZeroOption) (l : List Move) (hc : Laid c) :
    Measurable fun ω =>
      ((l.map (decide' o (X ω))).takeWhile fun d => decide (d.post ≤ c ω)).length := by
  induction l with
  | nil => exact measurable_const
  | cons e l ih =>
    have he := (post_laid hX e.1).le hc
    let k (ω : Ω) := ((l.map (decide' o (X ω))).takeWhile fun d => decide (d.post ≤ c ω)).length
    have hm : Measurable fun ω => if e.1.post (X ω) ≤ c ω then k ω + 1 else 0 :=
      Measurable.ite he ((measurable_of_countable Nat.succ).comp ih) measurable_const
    convert! hm using 1
    funext ω
    by_cases h : e.1.post (X ω) ≤ c ω <;> simp [h, k, decide']

theorem site_test (hX : Measurable X) (o : ZeroOption) (i : Text) (hc : Laid c) :
    Measurable fun ω => (written o (a ω) (b ω) i (X ω)).site (c ω) := by
  have he (ω : Ω) : (written o (a ω) (b ω) i (X ω)).word = i.2.map Prod.snd := by
    rw [History.word, written]
    exact List.map_map
  simp only [History.site, he]
  exact (measurable_of_countable (Cell.tracedSites (i.2.map Prod.snd) i.1)).comp
    (length_test hX o i.2 hc)

private lemma order_test (hX : Measurable X) (o : ZeroOption) (l : List Move) :
    MeasurableSet {ω | (l.map (decide' o (X ω))).Pairwise fun d e => d.post < e.post} := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.pairwise_cons, List.forall_mem_map, ofPred_and]
    exact (test_forall fun f => test_imp (test_const (f ∈ l))
      ((post_laid hX e.1).lt (post_laid hX f.1))).inter ih

private lemma ok_test (hX : Measurable X) (o : ZeroOption) (i : Text) (j : Code) :
    MeasurableSet {ω | j.ok o ((written o (a ω) (b ω) i (X ω)).site (j.pre (X ω)))} :=
  site_test hX o i (pre_laid hX j) (Set.to_countable {k | j.ok o k}).measurableSet

theorem correct_test (hX : Measurable X) (ha : Laid a) (hb : Laid b) (o : ZeroOption) (i : Text) :
    MeasurableSet {ω | Correct o (written o (a ω) (b ω) i (X ω)) (X ω)} := by
  have h1 : MeasurableSet {ω | ∀ d ∈ i.2.map (decide' o (X ω)), d.Allowed ∧ d.post ≤ b ω ∧
      ∃ j : Code, a ω ≤ j.pre (X ω) ∧ j.act o (X ω) ∧
        j.ok o ((written o (a ω) (b ω) i (X ω)).site (j.pre (X ω))) ∧
        d.post = j.post (X ω) ∧ d.tag = j.tag o} := by
    simp only [List.forall_mem_map]
    refine test_forall fun e => test_imp (test_const (e ∈ i.2)) ?_
    have hu : MeasurableSet {ω | (decide' o (X ω) e).Allowed} := by
      simp only [decide', Decision.Allowed]
      exact test_const _
    exact hu.inter (((post_laid hX e.1).le hb).inter (test_exists fun j =>
      (ha.le (pre_laid hX j)).inter ((act_test hX o j).inter ((ok_test hX o i j).inter
        (((post_laid hX e.1).eq (post_laid hX j)).inter (test_const (e.1.tag o = j.tag o)))))))
  have h2 (j : Code) : MeasurableSet {ω | ∃ d ∈ i.2.map (decide' o (X ω)),
      d.post = j.post (X ω) ∧ d.tag = j.tag o} := by
    simp only [List.mem_map, exists_exists_and_eq_and]
    exact test_exists fun e => (test_const (e ∈ i.2)).inter
      (((post_laid hX e.1).eq (post_laid hX j)).inter (test_const (e.1.tag o = j.tag o)))
  exact (ha.isLayer o).inter ((hb.isLayer o).inter ((ha.le hb).inter ((order_test hX o i.2).inter
    (h1.inter (test_forall fun j => test_imp (ha.le (pre_laid hX j))
      (test_imp ((post_laid hX j).le hb) (test_imp (act_test hX o j)
        (test_imp (ok_test hX o i j) (h2 j)))))))))

/-- The reward is read from the text alone. -/
lemma written_reward (o : ZeroOption) (a b a' b' : Layer) (i : Text) (Y Z : AxisZ) :
    (written o a b i Y).reward = (written o a' b' i Z).reward := by
  simp only [History.reward, written, List.map_map, Function.comp_def, decide', Decision.reward]

end TetrominoDeposition.Exchange.Radii
