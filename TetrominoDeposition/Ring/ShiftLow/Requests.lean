/-
Le Chen. A decreasing test that reads projected interval counts. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ShiftLow.Target
public import TetrominoDeposition.Ring.ConditionalLow.Realize
public import TetrominoDeposition.Cell.Field

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Intervals

open Graphical Lift Confined Shortfall

/-- Check the requested launch by looking only for a positive count
on the indicated half-open bin. A rational lower cut separates the
earlier requests from this one. -/
def asks (L : ℕ) (D : Data) (s : Time) : List ℤ → Time → ℤ → ℤ → Prop
  | [], _, _, q => q = 0
  | c :: cs, t, x, q =>
    ∃ (e : Bool) (r : ℚ),
      c ∈ readers (Cell.cell e) ∧ s ≤ stamp r ∧ stamp r < t ∧
      0 < D ((rep L x,e),stamp r,t) ∧
      asks L D s cs (stamp r) (x+c) (q - weight (Cell.cell e) 0 c)

lemma asks_meas (L : ℕ) (s : Time) (cs : List ℤ) (t : Time) (x q : ℤ) :
    MeasurableSet {D | asks L D s cs t x q} := by
  induction cs generalizing t x q with
  | nil =>
    simp only [asks]
    exact test_const _
  | cons c cs ih =>
    simp only [asks]
    refine test_exists fun e => test_exists fun r => ?_
    simp only [ofPred_and]
    refine (test_const _).inter
      ((test_const _).inter ((test_const _).inter (MeasurableSet.inter ?_ (ih _ _ _))))
    exact measurableSet_lt measurable_const (measurable_pi_apply _)

lemma asks_mono {L : ℕ} {D E : Data} {s t : Time} {cs : List ℤ} {x q : ℤ}
    (h : D ≤ E) (ha : asks L D s cs t x q) : asks L E s cs t x q := by
  induction cs generalizing t x q with
  | nil => simpa only [asks] using ha
  | cons c cs ih =>
    rw [asks] at ha ⊢
    obtain ⟨e,r,hc,hs,ht,hd,hr⟩ := ha
    exact ⟨e,r,hc,hs,ht,hd.trans_le (h _),ih hr⟩

/-- Adding a launch can only increase the count in each available bin. -/
lemma insert_region (A : Cell.Tag → Set Time) (p : Cell.Tag) (u : Time) (X : Cell.ClockField) :
    Cell.region A X ≤ Cell.region A (Cell.insertAt p u X) := by
  rintro ⟨b,s,t⟩
  simp only [Cell.region]
  split
  · next hc =>
    unfold Cell.insertAt
    by_cases hs : p = b ∧ u ≤ s
    · rw [ite_eq_left hs,ite_eq_left (And.intro hs.1 (hs.2.trans hc.1))]
      omega
    · rw [ite_eq_right hs]
      omega
  · exact le_rfl

/-- Reject a request only when it is confined and beats the threshold
strictly. The visited set includes the two endpoints. -/
def localTest (L : ℕ) (s t : Time) (z : ℤ) (J : Set ℤ) (e : ℝ) : Set Data :=
  {D | ¬ ∃ (q : ℤ) (cs : List ℤ), seen z (visits z cs) ⊆ J ∧ e < (q:ℝ) ∧ asks L D s cs t z q}

lemma localTest_meas (L : ℕ) (s t : Time) (z : ℤ) (J : Set ℤ) (e : ℝ) :
    MeasurableSet (localTest L s t z J e) := by
  unfold localTest
  exact (test_exists fun q => test_exists fun cs =>
    (test_const _).inter ((test_const _).inter (asks_meas L s cs t z q))).compl

lemma localTest_decreasing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : unitInterval)
    (X : Ω → Cell.ClockField) (A : Cell.Tag → Set Time)
    (L : ℕ) (s t : Time) (z : ℤ) (J : Set ℤ) (e : ℝ) :
    Cell.MonotoneByInsertion P α X false (Cell.region A ⁻¹' localTest L s t z J e) := by
  intro p _
  refine Eventually.of_forall fun u => Eventually.of_forall fun ω => ?_
  change (Cell.region A (Cell.insertAt p u.toNNReal (X ω)) ∈ localTest L s t z J e →
    Cell.region A (X ω) ∈ localTest L s t z J e)
  rintro h ⟨q,cs,hj,hq,ha⟩
  exact h ⟨q,cs,hj,hq,asks_mono (insert_region _ _ _ _) ha⟩

end TetrominoDeposition.Ring.Intervals
