/-
Index a marked point by its anchor and zero-based arrival number. Every
query has a fixed outer horizon T. Interior queries may use smaller random
windows, always comparing the same countable collection of time stamps.
-/
module

public import TetrominoDeposition.Graphical.Selection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Graphical

abbrev Key := ℤ × ℕ

def stamp (n : Counts) (T : Time) (p : Key) := arrival n p.1 T p.2

def visible (n : Counts) (b : Marks) (T : Time) (x : ℤ) (w : Set Time) (p : Key) :=
  p.2 < n p.1 T ∧ stamp n T p ∈ w ∧ x-p.1 ∈ footprint (b p)

def latest (n : Counts) (b : Marks) (T : Time) (x : ℤ) (w : Set Time) (p : Key) :=
  visible n b T x w p ∧ ∀ q, visible n b T x w q → stamp n T q ≤ stamp n T p

variable {n : Counts} {b : Marks} {a x : ℤ} {g : Mark} {T u : Time}
  {w : Set Time} {p q : Key}

lemma same_launch (h : regular n) {a' : ℤ} {g' : Mark} (ha : fires n b a u g)
    (ha' : fires n b a' u g') : a' = a ∧ g' = g := by
  have he : a' = a := by
    by_contra hn
    exact ha'.1.2.ne (((h a).2.2.2.2 u ha.1).2 a' hn).symm
  subst a'
  exact ⟨rfl, ha'.2.symm.trans ha.2⟩

lemma stamp_spec (h : regular n) (hp : p.2 < n p.1 T) (b : Marks) :
    fires n b p.1 (stamp n T p) (b p) := by
  obtain ⟨hr, he⟩ := arrival_spec h hp
  exact ⟨hr, by rw [stamp, he]⟩

lemma stamp_injective (h : regular n) (hp : p.2 < n p.1 T) (hq : q.2 < n q.1 T)
    (he : stamp n T p = stamp n T q) : p = q := by
  obtain ⟨hr, hi⟩ := arrival_spec h hp
  obtain ⟨hr', hi'⟩ := arrival_spec h hq
  change stamp n T p = stamp n T q at he
  unfold stamp at he
  rw [he] at hr hi
  have ha : p.1 = q.1 := by
    by_contra hn
    exact hr.2.ne (((h q.1).2.2.2.2 _ hr').2 _ hn).symm
  rw [ha] at hi
  exact Prod.ext ha (hi.symm.trans hi')

lemma visible_cover (h : regular n) (hv : visible n b T x w p) :
    cover n b x (stamp n T p) := ⟨_, _, stamp_spec h hv.1 b, hv.2.2⟩

lemma visible_index (h : regular n) (hw : ∀ v ∈ w, v ≤ T) (hu : u ∈ w)
    (ha : fires n b a u g) (hj : x-a ∈ footprint g) :
    ∃ p, visible n b T x w p ∧ stamp n T p = u ∧ p.1 = a ∧ b p = g := by
  obtain ⟨i, hi, he, hb⟩ := (fires_iff_index h b (hw u hu) g).mp ha
  refine ⟨(a,i), ⟨hi, ?_, ?_⟩, he, rfl, hb⟩
  · change arrival n a T i ∈ w
    rwa [he]
  · simpa only [hb] using hj

lemma latest_unique (h : regular n) (hw : ∀ v ∈ w, v ≤ T) (hu : u ∈ w)
    (ha : fires n b a u g) (hj : x-a ∈ footprint g)
    (hl : ∀ v ∈ w, cover n b x v → v ≤ u) :
    ∃ p, uniqueAt (latest n b T x w) p ∧ stamp n T p = u ∧ p.1 = a ∧ b p = g := by
  obtain ⟨p, hp, he, he₁, he₂⟩ := visible_index h hw hu ha hj
  have hmax (q : Key) (hq : visible n b T x w q) : stamp n T q ≤ stamp n T p :=
    (hl _ hq.2.1 (visible_cover h hq)).trans_eq he.symm
  refine ⟨p, ⟨⟨hp, hmax⟩, fun q hq => ?_⟩, he, he₁, he₂⟩
  exact stamp_injective h hq.1.1 hp.1 ((hmax q hq.1).antisymm (hq.2 p hp))

lemma visible_stopped (n : Counts) (b : Marks) (T : Time) (x : ℤ)
    (w : Set Time) (p : Key) :
    visible (stopped n b T).1 (stopped n b T).2 T x w p ↔ visible n b T x w p := by
  unfold visible stamp
  rw [arrival_stopped]
  by_cases hp : p.2 < n p.1 T <;> simp [stopped, hp]

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Marks} {W : Ω → Set Time}

lemma stamp_measurable (hn : Measurable N) (T : Time) (p : Key) :
    Measurable (fun ω => stamp (N ω) T p) :=
  (measurable_arrival _ _ _).comp hn

lemma visible_measurable (hn : Measurable N) (hb : Measurable B)
    (hw : ∀ p : Key, MeasurableSet {ω | stamp (N ω) T p ∈ W ω}) (x : ℤ) (p : Key) :
    MeasurableSet {ω | visible (N ω) (B ω) T x (W ω) p} := by
  have hset : MeasurableSet {g : Mark | x-p.1 ∈ footprint g} := (to_countable _).measurableSet
  exact (measurableSet_lt measurable_const hn.eval.eval).inter
    ((hw p).inter (hb.eval hset))

lemma latest_measurable (hn : Measurable N) (hb : Measurable B)
    (hw : ∀ p : Key, MeasurableSet {ω | stamp (N ω) T p ∈ W ω}) (x : ℤ) (p : Key) :
    MeasurableSet {ω | latest (N ω) (B ω) T x (W ω) p} :=
  (visible_measurable hn hb hw x p).inter (test_forall fun q =>
    test_imp (visible_measurable hn hb hw x q)
      (measurableSet_le (stamp_measurable hn T q) (stamp_measurable hn T p)))

end TetrominoDeposition.Graphical
