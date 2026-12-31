/-
Le Chen. P:sh-chord, U1: the reach as a measurable reading of the clock record, its restart,
its translation, and the reach after at most one ring in a short window. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ReachPath
public import TetrominoDeposition.Cell.ConnectionTest
public import TetrominoDeposition.Cell.SpatialLaw
public import TetrominoDeposition.Cell.RestartInputs
public import TetrominoDeposition.Cell.TwoProfiles.Search.Coins

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Reach

open Graphical Cell

variable {n : Counts} {b : Marks} {s r t a : Time} {x y z d : ℤ} {k : ℕ} {e : Bool}

/-- The record has a route from the output y at time t to x at time zero. -/
def test (t : Time) (x y : ℤ) : Set Catalogue := {r | ∃ q : ℤ, probe (initialWindow t) x y q r}

lemma test_meas (t : Time) (x y : ℤ) : MeasurableSet (test t x y) := by
  rw [show test t x y = ⋃ q : ℤ, {r | probe (initialWindow t) x y q r} by ext; simp [test]]
  exact .iUnion fun q => probe_meas _ _ _ _

lemma test_iff (hn : good n) (b : Marks) : (n,b) ∈ test t x y ↔ reached n b 0 t x y := by
  rw [iff_route]
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨a,⟨cs,hc⟩,-⟩ := (probe_iff hn).1 h
    exact ⟨cs,a,hc⟩
  · rintro ⟨cs,q,h⟩
    exact ⟨q,(probe_iff hn).2 ⟨q,⟨cs,h⟩,le_rfl⟩⟩

lemma cut_twice (a : Time) (x : Catalogue) : atCut a (atCut a x) = atCut a x := by
  refine Prod.ext ?_ ?_
  · funext i r; simp [atCut,stopped]
  · funext p
    simp only [atCut,stopped,min_self]
    split_ifs <;> rfl

/-- The test up to t reads the record up to t. -/
lemma test_cut (r : Catalogue) : atCut t r ∈ test t x y ↔ r ∈ test t x y := by
  have h (h : Profile ℕ) : flow raise (atCut t r).1 (atCut t r).2 0 h t y =
      flow raise r.1 r.2 0 h t y := by
    change readAt raise 0 t y (atCut t (atCut t r),h) = readAt raise 0 t y (atCut t r,h)
    rw [cut_twice]
  simp only [test,probe,initialWindow,mem_ofPred_eq,h]

lemma test_resume (hn : good n) (b : Marks) (a : Time) :
    resumeAt a (n,b) ∈ test t x y ↔ reached n b a (a+t) x y := by
  have hr := resume_routes hn a b
  refine (test_iff hr.1 _).trans ?_
  rw [iff_route,iff_route]
  refine exists_congr fun cs => exists_congr fun q => ?_
  have h := hr.2 (initialWindow t) y cs x q
  simp only [initialWindow,add_zero] at h
  exact h

/-- The number of sites reached, read from the record. -/
def reading (e : Bool) (t : Time) (y : ℤ) (r : Catalogue) : ℕ :=
  extent fun k => r ∈ test t (y + dir e * k) y

lemma extent_meas {X : Type*} [MeasurableSpace X] {p : X → ℕ → Prop}
    (h : ∀ k, MeasurableSet {x | p x k}) : Measurable fun x => extent (p x) := by
  classical
  refine measurable_to_countable' fun k => ?_
  have e : (fun x => extent (p x)) ⁻¹' {k} =
      {x | (¬ p x (k+1) ∧ ∀ j < k, p x (j+1)) ∨ (k = 0 ∧ ∀ j, p x (j+1))} := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,mem_ofPred_eq,extent]
    split
    · next hf =>
      rw [Nat.find_eq_iff]
      simp only [not_not]
      exact ⟨Or.inl,fun g => g.resolve_right fun g => hf.elim fun j hj => hj (g.2 j)⟩
    · next hf =>
      push Not at hf
      exact ⟨fun g => Or.inr ⟨g.symm,hf⟩,
        fun g => g.elim (fun g => (g.1 (hf k)).elim) fun g => g.1.symm⟩
  rw [e]
  have h₁ : MeasurableSet {x | ¬ p x (k+1)} := (h _).compl
  have h₂ : MeasurableSet {x | ∀ j, j < k → p x (j+1)} :=
    test_forall fun j => by by_cases hj : j < k <;> simp [hj,h (j+1)]
  have h₃ : MeasurableSet {x | ∀ j, p x (j+1)} := test_forall fun j => h (j+1)
  exact (h₁.inter h₂).union ((MeasurableSet.const (k = 0)).inter h₃)

lemma reading_meas (e : Bool) (t : Time) (y : ℤ) : Measurable (reading e t y) :=
  extent_meas fun _ => test_meas _ _ _

lemma reading_cut (r : Catalogue) : reading e t y (atCut t r) = reading e t y r := by
  simp only [reading,test_cut]

lemma reading_eq (hn : good n) (b : Marks) : reading e t y (n,b) = out e n b 0 t y := by
  simp only [reading,test_iff hn,out]

lemma reading_resume (hn : good n) (b : Marks) (a : Time) :
    reading e t y (resumeAt a (n,b)) = out e n b a (a+t) y := by
  simp only [reading,test_resume hn,out]

lemma reached_shift (h : reached n b s t x y) (d : ℤ) :
    reached (shift d n) (shiftMarks d b) s t (x-d) (y-d) := by
  obtain ⟨cs,q,h⟩ := iff_route.1 h
  exact of_route (TwoProfiles.route_shift h d)

lemma reached_move (d : ℤ) :
    reached (shift d n) (shiftMarks d b) s t x y ↔ reached n b s t (x+d) (y+d) := by
  constructor
  · intro h
    have k := reached_shift h (-d)
    have e1 : shift (-d) (shift d n) = n := by funext i; simp [shift]
    have e2 : shiftMarks (-d) (shiftMarks d b) = b := by funext p; simp [shiftMarks]
    rwa [e1,e2,sub_neg_eq_add,sub_neg_eq_add] at k
  · intro h
    simpa using reached_shift h d

lemma out_move (d : ℤ) : out e (shift d n) (shiftMarks d b) s t y = out e n b s t (y+d) := by
  simp only [out,reached_move]
  congr 1
  funext k
  rw [show y + dir e * k + d = y + d + dir e * k by ring]

end TetrominoDeposition.Sh.Reach
