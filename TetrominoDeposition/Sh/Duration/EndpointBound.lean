/-
Le Chen. T:sh-order. Measurable endpoint restrictions for the square. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.Contacts.ReaderPeak
public import TetrominoDeposition.Sh.Words
public import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Duration

open Graphical

/-- All finite passages from x to an output y in J obey the prescribed ceiling.
An absent passage imposes no condition. -/
def endpointBound (n : Counts) (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) : Prop :=
  ∀ y ∈ J, ∀ (x : ℤ) (q : ℝ), best 1 n full 0 t x y = ↑q → q ≤ R x y

/-- Read the bound through the countable list of attainable lengths. -/
def endpointEvent (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) : Set Counts :=
  {n | ∀ y ∈ J, ∀ (x : ℤ) (k : ℕ), Contacts.Reader.reaches n t 0 t x y k → (k : ℝ) ≤ R x y}

lemma endpointEvent_meas (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) :
    MeasurableSet (endpointEvent t J R) := by
  apply test_forall
  intro y
  apply test_imp (test_const _)
  apply test_forall
  intro x
  apply test_forall
  intro k
  exact test_imp (Contacts.Reader.reaches_meas (N := id) (s := fun _ => 0)
    (t := fun _ => t) measurable_id measurable_const measurable_const t x y k) (test_const _)

variable {n : Counts}

lemma endpointBound_moves (hn : good n) (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) :
    endpointBound n t J R ↔ ∀ y ∈ J, ∀ (x : ℤ) (cs : List ℤ) (q : ℝ),
      moves 1 n full 0 y (Ioc 0 t) cs x q → q ≤ R x y := by
  constructor
  · intro h y hy x cs q hcs
    have hq : q ∈ valuesAt 1 n full 0 t x y := ⟨cs,hcs⟩
    have hle := le_best hn bot_le hq
    obtain ⟨v,hv,_⟩ := optimal hn bot_le (ne_bot_of_le_ne_bot WithBot.coe_ne_bot hle)
    exact ((best_coe hn bot_le).mp hv).2 hq |>.trans (h y hy x v hv)
  · intro h y hy x q hq
    obtain ⟨cs,hcs⟩ := ((best_coe hn bot_le).mp hq).1
    exact h y hy x cs q hcs

lemma endpointEvent_iff (hn : good n) (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) :
    n ∈ endpointEvent t J R ↔ endpointBound n t J R := by
  rw [endpointBound_moves hn]
  constructor
  · intro h y hy x cs q hcs
    have he := hcs.2.trans (Contacts.reward_full cs)
    rw [he] at hcs ⊢
    exact h y hy x cs.length ((Contacts.Reader.reaches_iff hn.1 le_rfl).mpr ⟨cs,hcs⟩)
  · intro h y hy x k hk
    obtain ⟨cs,hcs⟩ := (Contacts.Reader.reaches_iff hn.1 le_rfl).mp hk
    exact h y hy x cs k hcs

lemma endpointBound_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (hc : Clocks P N)
    (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) :
    NullMeasurableSet {ω | endpointBound (N ω) t J R} P := by
  refine (hc.1 (endpointEvent_meas t J R)).nullMeasurableSet.congr ?_
  filter_upwards [Cell.search_event hc] with ω hω
  exact endpointEvent_iff hω.1 t J R

end TetrominoDeposition.Sh.Duration
