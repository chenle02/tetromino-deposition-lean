/- Le Chen. P:sh-chord B4. A selected fresh route continued into an older flat profile. -/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.Base
public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.AgeMean

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs

open Graphical Cell

namespace Step

variable {χ : Catalogue → ℤ × ℤ} {a t : Time} {i : ℤ}

def choice (χ : Catalogue → ℤ × ℤ) (t : Time) (i : ℤ) (R : Catalogue) : ℤ × ℤ :=
  χ (stopped (shift i R.1) (shiftMarks i R.2) t)

lemma choice_meas (hχ : Measurable χ) (t : Time) (i : ℤ) : Measurable (choice χ t i) := by
  have hn : Measurable (shift (A := Time → ℕ) i) :=
    Measurable.of_eval fun z => measurable_pi_apply (z+i)
  have hb : Measurable (shiftMarks i) :=
    Measurable.of_eval fun p => measurable_pi_apply (p.1+i,p.2)
  exact hχ.comp ((measurable_stopped t).comp (hn.prodMap hb))

def valid (χ : Catalogue → ℤ × ℤ) (t : Time) (i : ℤ) : Set Catalogue :=
  {R | choice χ t i R ∈ tested R i (initialWindow t) .output}

lemma valid_meas (hχ : Measurable χ) (t : Time) (i : ℤ) : MeasurableSet (valid χ t i) := by
  have eq : valid χ t i = {R | ∃ p : ℤ × ℤ,
      choice χ t i R = p ∧ p ∈ tested R i (initialWindow t) .output} := by
    ext R
    simp [valid]
  rw [eq]
  exact test_exists fun p => (measurableSet_eq_fun (choice_meas hχ t i)
    (measurable_const (a := p))).inter (tested_meas i (initialWindow t) .output p)

def reward (χ : Catalogue → ℤ × ℤ) (t : Time) (i : ℤ) (R : Catalogue) : ℝ :=
  (choice χ t i R).2

lemma reward_meas (hχ : Measurable χ) (t : Time) (i : ℤ) : Measurable (reward χ t i) :=
  (measurable_of_countable (fun q : ℤ => (q:ℝ))).comp (choice_meas hχ t i).snd

/-- Value at the output obtained by following the selected route back
to the cut, then using the older flat winner at that input. -/
def candidate (χ : Catalogue → ℤ × ℤ) (a t : Time) (i : ℤ) (p : Catalogue × Catalogue) :=
  Trial.flat a (i + (choice χ t i p.2).1) p.1 + reward χ t i p.2

lemma candidate_meas (hχ : Measurable χ) (a t : Time) (i : ℤ) :
    Measurable (candidate χ a t i) := by
  have hm : Measurable (fun p : Catalogue × ℤ => Trial.flat a p.2 p.1) :=
    measurable_from_prod_countable_left (Trial.flat_meas a)
  have hs : Measurable (fun p : Catalogue × Catalogue => (p.1,i + (choice χ t i p.2).1)) :=
    measurable_fst.prodMk (((choice_meas hχ t i).fst.comp measurable_snd).const_add i)
  exact (hm.comp hs).add ((reward_meas hχ t i).comp measurable_snd)

lemma bounds {n : Counts} {b : Marks} (hn : good n) (hd : exactDepth n)
    (h : resumeAt a (n,b) ∈ valid χ t i) :
    reward χ t i (resumeAt a (n,b)) ≤ candidate χ a t i (cutPair a (n,b)) ∧
    candidate χ a t i (cutPair a (n,b)) ≤ lineScore n b i (initialWindow (a+t)) .output 0 := by
  let z := choice χ t i (resumeAt a (n,b))
  change z ∈ tested (elapsed a n,(resumeAt a (n,b)).2) i (initialWindow t) .output at h
  rw [tested_eq (elapsed_good hn a),choices_resume hn,move_initial] at h
  have hq : passage n b a (a+t) (i+z.1) i = ↑z.2 := h
  have hl : leg n b a (a+t) (i+z.1) i 0 z.2 := ⟨z.2,hq.ge,by simp⟩
  have hj := leg.join hn (bot_le : (0:Time) ≤ a) le_self_add
    (winning_leg hn hd b (initialWindow a) (i+z.1) .output 0) hl
  change (z.2 : ℝ) ≤ Trial.flat a (i+z.1) (atCut a (n,b)) + z.2 ∧
    Trial.flat a (i+z.1) (atCut a (n,b)) + z.2 ≤ _
  rw [Trial.flat_past hn hd]
  exact ⟨le_add_of_nonneg_left (lineScore_nonneg hn hd),
    leg.to_output (v := initialWindow (a+t)) hj hn hd⟩

variable {μ : Measure Mark} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Marks} {r M v ε : ℝ}

lemma valid_ae (hc : Inputs μ P N B) (hw : NearAt μ P N B v M r ε χ) (a : Time) (i : ℤ) :
    ∀ᵐ ω ∂P, resumeAt a (recordOf N B ω) ∈ valid χ (chordTime μ r) i := by
  refine (cut_inputs hc a).2.symm.ae_mem_snd (valid_meas hw.1 (chordTime μ r) i) ?_
  filter_upwards [search_event hc.1,(hw.2 i).1] with ω hω hi
  change choice χ (chordTime μ r) i (recordOf N B ω) ∈
    tested (N ω,B ω) i (initialWindow (chordTime μ r)) .output
  rw [tested_eq hω.1]
  exact hi.1

end Step
end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
