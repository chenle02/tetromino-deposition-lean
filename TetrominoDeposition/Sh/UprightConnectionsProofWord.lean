/-
Le Chen. T:sh-order, I10c. P:sh-bar-count III.1, Chapter 20. The walk in Ring.Join keeps
its integer state. Every stay pays four and every change pays three. The short end walks can
discard their rewards.
-/
module

public import TetrominoDeposition.Sh.UprightConnectionsTarget
public import TetrominoDeposition.Sh.Anchor.Probes
public import TetrominoDeposition.Shells.PassageAgreement.Triples
public import TetrominoDeposition.Ring.Join.Long
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.Upright.Joins

open Graphical Cell Ring.Join

def units (w : List ℤ) : ℤ := 3 * w.length + w.count 0

lemma units_real (w : List ℤ) : (units w : ℝ) = 4 * reward (3/4) w := by
  unfold units reward
  push_cast
  ring

lemma units_append (w l : List ℤ) : units (w ++ l) = units l + units w := by
  simp only [units, List.length_append, List.count_append]
  push_cast
  ring

lemma units_nonneg (w : List ℤ) : 0 ≤ units w := by
  unfold units
  positivity

/-- The underlying route still checks the latest ring at every site.
Its auxiliary one-cell weight never enters the steering cost. -/
def WeightedRoute (n : Counts) (b : Marks) (s : Time) (x : ℤ) (I : Set Time)
    (w : List ℤ) (y q : ℤ) : Prop :=
  (∃ r, Route n b s x I w y r) ∧ q = units w

lemma join_weighted {n : Counts} {b : Marks} {s r t : Time} {x y z : ℤ}
    {u w : List ℤ} {a d : ℤ} (hsr : s ≤ r) (hrt : r ≤ t)
    (h : WeightedRoute n b r x (Ioc r t) u y a) (g : WeightedRoute n b s y (Ioc s r) w z d) :
    WeightedRoute n b s x (Ioc s t) (u ++ w) z (d + a) := by
  obtain ⟨⟨_,hh⟩,rfl⟩ := h
  obtain ⟨⟨_,hg⟩,rfl⟩ := g
  exact ⟨⟨_,join_route hsr hrt hh hg⟩,(units_append _ _).symm⟩

lemma empty_route {n : Counts} {b : Marks} (s : Time) (x : ℤ) :
    WeightedRoute n b s x ∅ [] x 0 :=
  ⟨⟨0,Route.stop fun _ h => h.elim⟩,rfl⟩

lemma last_word {n : Counts} {b : Marks} {s t : Time} {x y : ℤ}
    (h : ∃ cs r, Route n b s x (Ioc s t) cs y r ∧ 0 ≤ r) :
    ∃ cs q, WeightedRoute n b s x (Ioc s t) cs y q ∧ 0 ≤ q := by
  obtain ⟨w,r,hw,_⟩ := h
  exact ⟨w,units w,⟨⟨r,hw⟩,rfl⟩,units_nonneg w⟩

section Read
open Shells.Diameter

/-- One countable test, valid even on records of unbounded search depth.
The test only uses the time slab on regular records. -/
def reaches (s t : Time) (x y q : ℤ) (n : Counts) : Prop :=
  ∃ i : Script, Anchor.axis n ∈ readSet (Anchor.pre t) (Anchor.pre s) i ∧
    i.1 = x ∧ (readHistory (Anchor.pre t) (Anchor.pre s) i (Anchor.axis n)).finish = y ∧
    q ≤ units (i.2.map Prod.snd)

lemma reaches_meas (s t : Time) (x y q : ℤ) :
    MeasurableSet {n | reaches s t x y q n} := by
  let z : Counts → Anchor.Probe.Input := fun n => (n,(t,false),(s,false),(s,false))
  have hz : Measurable z := measurable_id.prodMk measurable_const
  refine test_exists fun i => ?_
  simp only [ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · exact hz (Anchor.Probe.valid_meas i)
  exact (test_const (i.1 = x)).inter
    ((measurableSet_eq_fun ((Anchor.Probe.site_meas i Anchor.Probe.hi_meas).comp hz)
      (measurable_const (a := y))).inter (test_const (q ≤ units (i.2.map Prod.snd))))

lemma reaches_iff {n : Counts} (hn : regular n) {s t : Time} (hst : s ≤ t) {x y q : ℤ} :
    reaches s t x y q n ↔ ∃ w r, WeightedRoute n (marks full) s x (Ioc s t) w y r ∧ q ≤ r := by
  have h := Shells.PassageAgreement.triples hn full (storeField (fieldOf 0 full)) hst x
  have hw (i : Script) :
      (readHistory (Anchor.pre t) (Anchor.pre s) i (Anchor.axis n)).word = i.2.map Prod.snd := by
    simp [Shells.History.word,readHistory,List.map_map,Function.comp_def,readDecision]
  constructor
  · rintro ⟨i,hi,hx,hy,hq⟩
    let p := readHistory (Anchor.pre t) (Anchor.pre s) i (Anchor.axis n)
    refine ⟨p.word,units p.word,⟨⟨p.reward,?_⟩,rfl⟩,by rwa [hw]⟩
    change (p.word,y,p.reward) ∈ routes n (marks full) s t x
    rw [← h]
    exact ⟨p,readHistory_valid (Anchor.axis_regular hn) hi,hx,by rw [← hy]⟩
  · rintro ⟨cs,_,⟨⟨r,hr⟩,rfl⟩,hq⟩
    change (cs,y,r) ∈ routes n (marks full) s t x at hr
    rw [← h] at hr
    obtain ⟨p,hp,hx,he⟩ := hr
    obtain ⟨i,hi,rfl⟩ := (readHistory_iff (Anchor.axis_regular hn)).mp hp
    simp only [Prod.mk.injEq] at he
    exact ⟨i,hi,hx,he.2.1.symm,by rw [← hw]; rw [he.1] at hq; exact hq⟩

lemma route_transfer {n m : Counts} {s t : Time}
    (eq : ∀ i r, s < r → r ≤ t → (ring n i r ↔ ring m i r))
    {x y q : ℤ} {I : Set Time} {w : List ℤ}
    (hr : Route n (marks full) s x I w y q) (hi : I ⊆ Ioc s t) :
    Route m (marks full) s x I w y q := by
  have hc {r : Time} (hr : r ∈ Ioc s t) {x} :
      cover n (marks full) x r ↔ cover m (marks full) x r := by
    simp only [cover,fires,marks,full,eq _ r hr.1 hr.2]
  induction hr with
  | stop h => exact Route.stop fun r h' h'' => h r h' ((hc (hi h')).mpr h'')
  | @step x I r i g d w y z hr hf hx hl hd _ ih =>
    refine Route.step hr (a := i) (g := g)
      ⟨(eq i r (hi hr).1 (hi hr).2).mp hf.1,hf.2⟩ hx
      (fun r' h' h'' => hl r' h' ((hc (hi h')).mpr h'')) hd (ih ?_)
    exact fun _ h' => ⟨h'.1,h'.2.le.trans (hi hr).2⟩

lemma reaches_local {n m : Counts} (hn : regular n) (hm : regular m)
    {s t : Time} (hst : s ≤ t) {x y q : ℤ}
    (eq : ∀ i r, s < r → r ≤ t → (ring n i r ↔ ring m i r)) :
    reaches s t x y q n ↔ reaches s t x y q m := by
  rw [reaches_iff hn hst,reaches_iff hm hst]
  constructor
  · rintro ⟨w,r,⟨⟨a,h⟩,hw⟩,hq⟩
    exact ⟨w,r,⟨⟨a,route_transfer eq h subset_rfl⟩,hw⟩,hq⟩
  · rintro ⟨w,r,⟨⟨a,h⟩,hw⟩,hq⟩
    exact ⟨w,r,⟨⟨a,route_transfer (fun i r u v => (eq i r u v).symm) h subset_rfl⟩,hw⟩,hq⟩

end Read
end TetrominoDeposition.Sh.Upright.Joins
