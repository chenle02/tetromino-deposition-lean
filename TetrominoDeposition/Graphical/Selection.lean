/-
Countable tests for marked input records. Ambiguous or empty selections
return a fixed fallback. The tests need only be measurable individually.
-/
module

public import TetrominoDeposition.Graphical.Arrivals

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Graphical

variable {Ω ι A : Type*} [MeasurableSpace Ω]

lemma test_exists [Countable ι] {p : Ω → ι → Prop}
    (h : ∀ i, MeasurableSet {ω | p ω i}) :
    MeasurableSet {ω | ∃ i, p ω i} := by
  rw [ofPred_exists (fun i ω => p ω i)]
  exact MeasurableSet.iUnion h

lemma test_forall [Countable ι] {p : Ω → ι → Prop}
    (h : ∀ i, MeasurableSet {ω | p ω i}) :
    MeasurableSet {ω | ∀ i, p ω i} := by
  rw [ofPred_forall (fun i ω => p ω i)]
  exact MeasurableSet.iInter h

lemma test_imp {p q : Ω → Prop} (hp : MeasurableSet {ω | p ω})
    (hq : MeasurableSet {ω | q ω}) : MeasurableSet {ω | p ω → q ω} := by
  simp only [imp_iff_not_or, ofPred_or]
  exact hp.compl.union hq

lemma test_const (p : Prop) : MeasurableSet {_ω : Ω | p} := by
  by_cases h : p <;> simp [h]

def uniqueAt (p : ι → Prop) (i : ι) := p i ∧ ∀ j, p j → j = i

def pick (p : ι → Prop) (f : ι → A) (a : A) : A := by
  classical
  exact if h : ∃ i, uniqueAt p i then f h.choose else a

lemma pick_eq {p : ι → Prop} (f : ι → A) (a : A) {i : ι} (h : uniqueAt p i) :
    pick p f a = f i := by
  have hh := Exists.intro i h
  unfold pick
  rw [dite_eq_left hh, h.2 _ hh.choose_spec.1]

lemma pick_default {p : ι → Prop} (f : ι → A) (a : A) (h : ∀ i, ¬p i) :
    pick p f a = a := by
  unfold pick
  exact dite_eq_right fun ⟨i, hi⟩ => h i hi.1

lemma measurable_pick [Countable ι] [MeasurableSpace A]
    {p : Ω → ι → Prop} {f : Ω → ι → A} {a : Ω → A}
    (hp : ∀ i, MeasurableSet {ω | p ω i}) (hf : ∀ i, Measurable fun ω => f ω i)
    (ha : Measurable a) : Measurable (fun ω => pick (p ω) (f ω) (a ω)) := by
  have u (i : ι) : MeasurableSet {ω | uniqueAt (p ω) i} :=
    (hp i).inter (test_forall fun j => test_imp (hp j) (test_const (j = i)))
  intro s hs
  have eq : (fun ω => pick (p ω) (f ω) (a ω)) ⁻¹' s =
      {ω | ∃ i, uniqueAt (p ω) i ∧ f ω i ∈ s} ∪
      ({ω | ∃ i, uniqueAt (p ω) i}ᶜ ∩ a ⁻¹' s) := by
    ext ω
    simp only [mem_preimage, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    constructor
    · intro h
      by_cases h' : ∃ i, uniqueAt (p ω) i
      · obtain ⟨i, hi⟩ := h'
        rw [pick_eq _ _ hi] at h
        exact .inl ⟨i, hi, h⟩
      · exact .inr ⟨h', by simpa only [pick, dite_eq_right h'] using h⟩
    · rintro (⟨i, hi, h⟩ | ⟨he, h⟩)
      · rwa [pick_eq _ _ hi]
      · simpa only [pick, dite_eq_right he] using h
  rw [eq]
  exact (test_exists fun i => (u i).inter (hf i hs)).union
    ((test_exists u).compl.inter (ha hs))

/-- Read a stabilized sequence of countable states or use the fallback. -/
def stable (f : ℕ → A) (a : A) := pick (fun y => ∀ᶠ k in atTop, f k = y) id a

lemma stable_eq {f : ℕ → A} {y : A} (a : A) (h : ∀ᶠ k in atTop, f k = y) :
    stable f a = y := by
  refine pick_eq id a ⟨h, fun z hz => ?_⟩
  obtain ⟨k, hk, hk'⟩ := (hz.and h).exists
  exact hk.symm.trans hk'

lemma measurable_stable [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {f : Ω → ℕ → A} {a : Ω → A} (hf : ∀ k, Measurable fun ω => f ω k) (ha : Measurable a) :
    Measurable fun ω => stable (f ω) (a ω) := by
  refine measurable_pick (p := fun ω y => ∀ᶠ k in atTop, f ω k = y)
    (f := fun _ => id) ?_ (fun _ => measurable_const) ha
  intro y
  simp only [eventually_atTop]
  exact test_exists fun k => test_forall fun l =>
    test_imp (test_const (k ≤ l)) (hf l (measurableSet_singleton y))

end TetrominoDeposition.Graphical
