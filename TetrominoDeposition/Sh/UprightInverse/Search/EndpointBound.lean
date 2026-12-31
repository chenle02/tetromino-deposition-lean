/-
Le Chen. T:sh-order, I9c. Measurable endpoint restrictions for the upright bar. Book,
Chapter 20. Adapted from SQ1 Q11 Duration/EndpointBound.lean and the word reader in
UprightScales/ChoiceReader.lean.
-/
module

public import TetrominoDeposition.Sh.Words
public import TetrominoDeposition.Ages.InsertRing
public import TetrominoDeposition.Cell.Colour
public import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical Cell
open Ages.Diagram.Confined
open Ages.Diagram (confined_sum)
open Ages.Insert (tracks_field)

/-- All finite passages from x to an output y in J obey the prescribed ceiling.
An absent passage imposes no condition. -/
def endpointBound (n : Counts) (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) : Prop :=
  ∀ y ∈ J, ∀ (x : ℤ) (q : ℝ), best (3/4) n full 0 t x y = ↑q → q ≤ R x y

/-- The word records which steps stay and which move, so it determines the bar reward. -/
def endpointEvent (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) : Set Counts :=
  {n | ∀ y ∈ J, ∀ (x : ℤ) (cs : List ℤ) (k : ℤ),
    word (fieldOf n full) t cs y (Ioc 0 t) x k → reward (3/4) cs ≤ R x y}

lemma endpointEvent_meas (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) :
    MeasurableSet (endpointEvent t J R) := by
  have hm : Measurable fun n => fieldOf n full := by
    refine Measurable.of_eval fun i => ?_
    exact (measurable_pi_apply i.1).comp ((stream_measurable i.2).comp
      (measurable_id.prodMk measurable_const))
  refine test_forall fun y => test_imp (test_const _) (test_forall fun x =>
    test_forall fun cs => test_forall fun k => test_imp ?_ (test_const _))
  exact hm (word_meas t cs x y k (fun _ => Ioc 0 t)
    fun i p => arrive_meas t i p measurableSet_Ioc)

variable {n : Counts}

lemma endpointBound_moves (hn : good n) (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) :
    endpointBound n t J R ↔ ∀ y ∈ J, ∀ (x : ℤ) (cs : List ℤ) (q : ℝ),
      moves (3/4) n full 0 y (Ioc 0 t) cs x q → q ≤ R x y := by
  constructor
  · intro h y hy x cs q hcs
    have hq : q ∈ valuesAt (3/4) n full 0 t x y := ⟨cs,hcs⟩
    have hle := le_best hn bot_le hq
    obtain ⟨v,hv,_⟩ := optimal hn bot_le (ne_bot_of_le_ne_bot WithBot.coe_ne_bot hle)
    exact ((best_coe hn bot_le).mp hv).2 hq |>.trans (h y hy x v hv)
  · intro h y hy x q hq
    obtain ⟨cs,hcs⟩ := ((best_coe hn bot_le).mp hq).1
    exact h y hy x cs q hcs

lemma endpointEvent_iff (hn : good n) (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) :
    n ∈ endpointEvent t J R ↔ endpointBound n t J R := by
  have hw (x y : ℤ) (cs : List ℤ) (k : ℤ) :
      word (fieldOf n full) t cs y (Ioc 0 t) x k ↔
        Route n (marks full) 0 y (Ioc 0 t) cs x k := by
    simpa only [add_zero,zero_add] using
      word_iff (x := x) (k := k) hn.1 (tracks_field hn.1 full t _)
        (confined_sum cs y) Subset.rfl (moved_closed 0 0 t)
  rw [endpointBound_moves hn]
  constructor
  · rintro h y hy x cs _ ⟨⟨k,hk⟩,rfl⟩
    exact h y hy x cs k ((hw x y cs k).mpr hk)
  · intro h y hy x cs k hk
    exact h y hy x cs _ ⟨⟨k,(hw x y cs k).mp hk⟩,rfl⟩

lemma endpointBound_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (hc : Clocks P N)
    (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) :
    NullMeasurableSet {ω | endpointBound (N ω) t J R} P := by
  refine (hc.1 (endpointEvent_meas t J R)).nullMeasurableSet.congr ?_
  filter_upwards [Cell.search_event hc] with ω hω
  exact endpointEvent_iff hω.1 t J R

end TetrominoDeposition.Sh.Upright.Inverse.Search
