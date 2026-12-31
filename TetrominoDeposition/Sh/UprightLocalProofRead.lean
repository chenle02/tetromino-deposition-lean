/-
Le Chen. T:sh-order, I10f. A measurable search through confined candidates. Book,
Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightLocalTarget
public import TetrominoDeposition.Sh.Anchor.Base
public import TetrominoDeposition.Shells.Interior.CylConfined
public import TetrominoDeposition.Shells.Count.ReadLink

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.LocalBox

open Graphical Shells
open Anchor (Span axis pre post)

open Cell (AxisZ)
open Diameter (Script readHistory readDecision readSet readSet_meas readHistory_iff readHistory_valid
  read_start read_finish read_site probe probe_read)

/-- The script fixes the entire list of moves and tags. Only their
times depend on the record, so the total payment is fixed. -/
lemma cost_read (v : ℝ) (a b : Layer) (k : Script) :
    Measurable (fun X => cost v (readHistory a b k X)) := by
  have he (X : AxisZ) : cost v (readHistory a b k X) = cost v (readHistory a b k 0) := by
    simp only [cost, History.duration, pay, Bar.historyReward, readHistory, List.map_map,
      Function.comp_def, Bar.actionReward, readDecision]
  rw [funext he]
  exact measurable_const

def candidates (v h : ℝ) (a b : Layer) (A B J : Set ℤ) : Set Counts :=
  axis ⁻¹' {X | ∃ k : Script, X ∈ readSet a b k ∧
    (readHistory a b k X).start ∈ A ∧ (readHistory a b k X).finish ∈ B ∧
    cost v (readHistory a b k X) ≤ h ∧
    ∀ j, probe a b j X ∈ Icc a b → (readHistory a b k X).site (probe a b j X) ∈ J}

lemma candidates_meas (v h : ℝ) (a b : Layer) (A B J : Set ℤ) :
    MeasurableSet (candidates v h a b A B J) := by
  apply MeasurableSet.preimage _ Anchor.axis_meas
  refine test_exists fun k => (readSet_meas a b k).inter
    (((to_countable A).measurableSet.preimage (read_start a b k)).inter
    (((to_countable B).measurableSet.preimage (read_finish a b k)).inter
    ((measurableSet_le (cost_read v a b k) measurable_const).inter (test_forall fun j => ?_))))
  have hp := probe_read a b j
  exact test_imp (hp.inside _ _) ((to_countable J).measurableSet.preimage (read_site a b k hp))

variable {v h : ℝ} {a b : Layer} {I J A B : Set ℤ} {n : Counts}

lemma candidates_iff (hn : regular n) :
    n ∈ candidates v h a b A B J ↔
      ∃ p, path n a b p ∧ p.start ∈ A ∧ p.finish ∈ B ∧ cost v p ≤ h ∧ p.Confined none J := by
  have hr := Anchor.axis_regular hn
  constructor
  · rintro ⟨k,hk,hs,he,hc,hj⟩
    have hp := readHistory_valid hr hk
    exact ⟨_,hp,hs,he,hc,(Interior.cyl_confines_iff hr hp).mpr hj⟩
  · rintro ⟨p,hp,hs,he,hc,hj⟩
    obtain ⟨k,hk,rfl⟩ := (readHistory_iff hr).mp hp
    exact ⟨k,hk,hs,he,hc,(Interior.cyl_confines_iff hr hp).mp hj⟩

def gainEvent (v h : ℝ) (a b : Layer) (I J : Set ℤ) : Set Counts :=
  {n | ∀ i ∈ I, ∀ j ∈ I, n ∈ candidates v (-h) a b {i} {j} J}

lemma gain_meas (v h : ℝ) (a b : Layer) (I J : Set ℤ) :
    MeasurableSet (gainEvent v h a b I J) :=
  test_forall fun i => test_imp (test_const (i ∈ I)) (test_forall fun j =>
    test_imp (test_const (j ∈ I)) (candidates_meas _ _ _ _ _ _ _))

lemma gain_iff (hn : regular n) :
    n ∈ gainEvent v h a b I J ↔ boxGain v h a b I J n := by
  constructor
  · intro H i hi j hj
    obtain ⟨p,hp,hs,he,hc,hJ⟩ := (candidates_iff hn).mp (H i hi j hj)
    exact ⟨p,hp,hs,he,hJ,hc⟩
  · intro H i hi j hj
    obtain ⟨p,hp,hs,he,hJ,hc⟩ := H i hi j hj
    exact (candidates_iff hn).mpr ⟨p,hp,hs,he,hc,hJ⟩

lemma loss_iff (hn : regular n) :
    n ∈ (candidates v h a b I univ J)ᶜ ↔ boxLoss v h a b I J n := by
  rw [mem_compl_iff,candidates_iff hn]
  constructor
  · exact fun H p hp hs hJ => lt_of_not_ge fun hc => H ⟨p,hp,hs,mem_univ _,hc,hJ⟩
  · rintro H ⟨p,hp,hs,-,hc,hJ⟩
    exact (H p hp hs hJ).not_ge hc

end TetrominoDeposition.Sh.Upright.LocalBox
