/-
Le Chen. T:sh-order, I11d. P:sh-bar-count, A4. Confined links and both faces of the
restricted payment. Adapted from Shells.Count.{ReadLink,ReadReward}. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCountProofReadPrice
public import TetrominoDeposition.Shells.Count.ReadReward

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Counting

open Shells
open Cell (AxisZ Tag)
open Shells.Count (Face Rewards whole Narrow Early InBox Centre Packed Exterior Tests
  MeasurableFace MeasurableRewards tally Moment)

open Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid)
open Graphical (test_exists test_forall test_const test_imp)

open Diameter (read_start read_finish read_site Probe probe probe_read probe_pair
  probe_isLayer)

variable {v B W C y : ℝ} {X : AxisZ} {a b : Layer} {i j : AxisZ → ℤ}

def linkSet (v B W C y : ℝ) (a b : Layer) (i j : AxisZ → ℤ) : Set AxisZ :=
  {X | ∃ k : Script, X ∈ readSet a b k ∧ (readHistory a b k X).start = i X ∧
    (readHistory a b k X).finish = j X ∧ cost v (readHistory a b k X) ≤ C*B ∧
    ∀ n : Probe, probe a b n X ∈ Icc a b →
      (readHistory a b k X).site (probe a b n X) ∈ siteWindow y (C*W)}

lemma linkSet_meas (v B W C y : ℝ) (a b : Layer) (hi : Measurable i) (hj : Measurable j) :
    MeasurableSet (linkSet v B W C y a b i j) := by
  refine test_exists fun k => ?_
  have hc : Measurable (fun X => cost v (readHistory a b k X)) :=
    (measurable_const (a := v*(time b-time a))).sub
      (read_pay a b k)
  refine (readSet_meas a b k).inter ((measurableSet_eq_fun (read_start a b k) hi).inter
    ((measurableSet_eq_fun (read_finish a b k) hj).inter
      ((measurableSet_le hc measurable_const).inter (test_forall fun n => ?_))))
  have hm := probe_read a b n
  exact test_imp (hm.inside a b) ((Set.to_countable _).measurableSet.preimage (read_site a b k hm))

lemma linkSet_iff (hx : RegularAxis X) :
    X ∈ linkSet v B W C y a b i j ↔ Link v B W C y X a b (i X) (j X) := by
  constructor
  · rintro ⟨k,hk,hi,hj,hv,h⟩
    have hp := (readHistory_valid hx hk).1
    refine ⟨_,⟨readHistory_valid hx hk,hi,hj⟩,?_,hv⟩
    intro c hc
    obtain ⟨n,_,hl,hr,he,_⟩ := probe_pair hx hp hp hp.1 hc.2.1 b
    rw [← he]
    exact h n ⟨hl,hr.trans hc.2.2⟩
  · rintro ⟨p,⟨hp,hi,hj⟩,h,hv⟩
    obtain ⟨k,hk,rfl⟩ := (readHistory_iff hx).mp hp
    exact ⟨k,hk,hi,hj,hv,fun n hn => h _ ⟨probe_isLayer hp.1.1 hp.1.2.1 n X,hn⟩⟩

open Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid)
open Graphical (test_exists test_forall test_const test_imp)

open Diameter (Action layer_const read_post readDecision read_site)

def cutSum (a b : Layer) (l : List Action) (X : AxisZ) : ℤ :=
  (((l.map (readDecision X)).filter (fun d => decide (a < d.post ∧ d.post ≤ b))).map
    Bar.actionReward).sum

lemma cutSum_meas (a b : Layer) (l : List Action) : Measurable (cutSum a b l) := by
  induction l with
  | nil => exact measurable_const
  | cons d l ih =>
    let g := Graphical.weight (1,d.1.tag.2) 0 d.2
    have hc := ((layer_const a).lt (read_post d)).inter ((read_post d).le (layer_const b))
    have h : cutSum a b (d::l) = fun X =>
        if a < (readDecision X d).post ∧ (readDecision X d).post ≤ b then
          g + cutSum a b l X else cutSum a b l X := by
      funext X
      simp only [cutSum,List.map_cons,List.filter_cons,decide_eq_true_eq]
      split <;> rfl
    rw [h]
    exact Measurable.ite hc (measurable_const.add ih) ih

open Shells.Count (fullPath atCut atCut_meas)

lemma middleScore_meas (v N : ℝ) (i : Script) (a b : Layer) :
    Measurable (fun X => centred v ((fullPath N i X).restrict a b)) := by
  simp only [centred_eq]
  exact ((measurable_of_countable (fun n : ℤ => (n:ℝ)/4)).comp (cutSum_meas a b i.2)).sub
    (measurable_const (a := v*(time b-time a)))

end TetrominoDeposition.Sh.Upright.Counting
