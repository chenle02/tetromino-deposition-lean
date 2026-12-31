/-
Le Chen. P:sh-chord A4b. Measurable tests for both ends of a jump in a closed halo. Book,
Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Avoiding.Index
public import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Marked

open Graphical Cell
open Cell.Chord (clearSpan clear_test relativeSite)

variable {F : ℤ → Set Time} {T : Time} {X : Catalogue} {u : ℝ}

lemma halo_connected (T a l : Time) (ν : ℝ) (W : ℕ) (i y : ℤ) :
    OrdConnected (halo T a l ν W i y) := by
  refine ⟨fun s hs t ht r hr => ?_⟩
  refine ⟨⟨hs.1.1.trans_le hr.1,hr.2.trans ht.1.2⟩,?_⟩
  rcases le_total 0 ν with h|h
  · have hm : Monotone (fun z => relativeSite T ν z y) := by
      intro p q hp
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_left
        (show (p:ℝ) ≤ q from hp) _) h) _
    exact ⟨hs.2.1.trans (hm hr.1),(hm hr.2).trans ht.2.2⟩
  have hm : Antitone (fun z => relativeSite T ν z y) := by
    intro p q hp
    exact sub_le_sub_left (mul_le_mul_of_nonpos_left (sub_le_sub_left
      (show (p:ℝ) ≤ q from hp) _) h) _
  exact ⟨ht.2.1.trans (hm hr.2),(hm hr.1).trans hs.2.2⟩

lemma hit_index_meas (T : Time) (top : Bool) {q : Catalogue → Time} (hq : Measurable q)
    (y a : ℤ) (i : ℕ) (g : Mark) :
    MeasurableSet {X : Catalogue | hitIndex X T top (q X) y a i g} := by
  have hm : Measurable (fun X : Catalogue => X.2 (a,i)) := measurable_snd.eval
  have ha' : MeasurableSet {X : Catalogue | atIndex X.1 T (queryTimes top 0 (q X)) a i} := by
    apply index_meas (W:=fun X => queryTimes top 0 (q X)) measurable_fst
    intro z j
    have ha : Measurable fun X : Catalogue => arrival X.1 z T j :=
      (measurable_arrival z T j).comp measurable_fst
    cases top
    · exact (measurableSet_lt measurable_const ha).inter (measurableSet_lt ha hq)
    exact (measurableSet_lt measurable_const ha).inter (measurableSet_le ha hq)
  exact ha'.inter ((measurableSet_eq_fun hm (measurable_const (a:=g))).inter
    (test_const (y-a ∈ footprint g)))

lemma indexed_clear_meas (hf : ∀ z, OrdConnected (F z)) (T : Time)
    {q : Catalogue → Time} (hq : Measurable q) (top : Bool) (y : ℤ) (l : List ℤ) (x k : ℤ) :
    MeasurableSet {X : Catalogue | indexedClear F X T top (q X) y l x k} := by
  induction l generalizing top q y k with
  | nil =>
    simp only [indexedClear]
    exact (test_const (x = y)).inter ((test_const (k = 0)).inter
      ((clear_test (hf y) measurable_const hq).inter (test_forall fun a =>
        test_forall fun i => test_forall fun g => (hit_index_meas T top hq y a i g).compl)))
  | cons c l ih =>
    simp only [indexedClear]
    have ma (a : ℤ) (i : ℕ) : Measurable fun X : Catalogue => arrival X.1 a T i :=
      (measurable_arrival a T i).comp measurable_fst
    exact test_exists fun a => test_exists fun i => test_exists fun g =>
      (hit_index_meas T top hq y a i g).inter
        ((test_forall fun e => test_forall fun j => test_forall fun b =>
          test_imp (hit_index_meas T top hq y e j b) (measurableSet_le (ma e j) (ma a i))).inter
        ((test_const (c ∈ readers g)).inter ((clear_test (hf y) (ma a i) hq).inter
          (ih (ma a i) false (a+c) (k - weight g (y-a) c)))))

/-- A measurable version of the set of routes avoiding F. -/
def clearFamily (T : Time) (F : ℤ → Set Time) (X : Catalogue) : Set (List ℤ × ℤ × ℤ) :=
  {p | indexedClear F X T true T 0 p.1 p.2.1 p.2.2}

lemma clear_family_iff (hx : good X.1) {p : List ℤ × ℤ × ℤ} :
    p ∈ clearFamily T F X ↔ clearRoute F X.1 X.2 true T 0 p.1 p.2.1 p.2.2 :=
  indexed_clear_iff hx.1 le_rfl

lemma clear_family_meas (T : Time) (hf : ∀ z, OrdConnected (F z)) (p : List ℤ × ℤ × ℤ) :
    MeasurableSet {X | p ∈ clearFamily T F X} :=
  indexed_clear_meas hf T measurable_const true 0 p.1 p.2.1 p.2.2

lemma clear_family_finite (hx : good X.1) (T : Time) (F : ℤ → Set Time) :
    (clearFamily T F X).Finite :=
  ((path_formula hx X.2 0 T bot_le 0).1).subset fun _ hp =>
    clear_to_route ((clear_family_iff hx).mp hp)

variable {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma visit_null (hc : Inputs μ ρ frames flags) {pick : Pick} (hp : selected ρ T u pick)
    (a l : Time) (ν : ℝ) (W : ℕ) (i : ℤ) :
    NullMeasurableSet (visit T a l ν W i pick) ρ := by
  let F := halo T a l ν W i
  have h : MeasurableSet {f | ∃ p, pick f = p ∧ p ∉ clearFamily T F (tape f)} :=
    test_exists fun p => (hp.1 p).inter
      ((show Measurable tape from measurable_subtypeVal)
        (clear_family_meas T (halo_connected T a l ν W i) p)).compl
  refine h.nullMeasurableSet.congr ?_
  filter_upwards [search_event hc.1] with f hf
  have hg : good (tape f).1 := hf.1
  change (∃ p, pick f = p ∧ p ∉ clearFamily T F (tape f)) ↔ _
  have hclear := not_congr (clear_family_iff (F:=F) (T:=T) (p:=pick f) hg)
  constructor
  · rintro ⟨p,rfl,hp'⟩
    exact hclear.mp hp'
  exact fun hv => ⟨pick f,rfl,hclear.mpr hv⟩

end TetrominoDeposition.Sh.Link.Marked
