/-
Le Chen. T:sh-order, I10f. Countable probes for weighted barriers, following
Shells.GainPeak. Book, Chapters 16 and 20.
-/
module
public import TetrominoDeposition.Shells.CuttingPlanarity.Cutting

public import TetrominoDeposition.Sh.UprightRepeatProofCore
public import TetrominoDeposition.Shells.GainPeak

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Repetition

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales Shape)

open Diameter
open Shells.Variables (time_mono)
open GainPeak (probe_down probe_up)

variable {X : AxisZ} {a b : Layer} {p : History} {v r : ℝ}

/-- The largest subcost is attained between two probes. -/
lemma peak_iff (hX : RegularAxis X) (hp : p.Across X none a b) :
    BarrierAtMost v r p ↔ 0 ≤ r ∧ ∀ j k, a ≤ probe a b j X → probe a b k X ≤ b →
      probe a b j X ≤ probe a b k X →
        cost v (p.restrict (probe a b j X) (probe a b k X)) ≤ r := by
  have ha : IsLayer none a := hp.2.1 ▸ hp.1.1
  have hb : IsLayer none b := hp.2.2 ▸ hp.1.2.1
  constructor
  · rintro ⟨hr,h⟩
    refine ⟨hr,fun j k h1 h2 h3 => h _ _ ⟨probe_isLayer ha hb j X,?_⟩
      ⟨probe_isLayer ha hb k X,?_⟩ h3⟩
    · rw [hp.2.1,hp.2.2]; exact ⟨h1,h3.trans h2⟩
    · rw [hp.2.1,hp.2.2]; exact ⟨h1.trans h3,h2⟩
  rintro ⟨hr,h⟩
  refine ⟨hr,fun c d hc hd hcd => ?_⟩
  have h0 := reward_nonneg (Variables.cut_valid (CuttingPlanarity.cutting X) hp.1 hc hd hcd)
  have hdur : 0 ≤ time d - time c := sub_nonneg.mpr (time_mono hcd)
  rcases le_or_gt v 0 with hv | hv
  · refine le_trans ?_ hr
    have h1 : v * (time d - time c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hv hdur
    change v * (time d - time c) - pay (p.restrict c d) ≤ 0
    linarith
  obtain ⟨j,h1,h2,h3⟩ := probe_down hX hp hc
  obtain ⟨k,h4,h5,h6⟩ := probe_up hX hp hd
  refine le_trans ?_ (h j k h1 h5 (h2.trans (hcd.trans h4)))
  have he : pay (p.restrict c d) =
      pay (p.restrict (probe a b j X) (probe a b k X)) := by
    simp only [pay, Bar.historyReward, History.restrict]
    congr 4
    refine List.filter_congr fun s hs => ?_
    refine decide_eq_decide.mpr (and_congr ?_ ⟨fun h => h.trans h4,h6 s hs⟩)
    rw [← not_le,← not_le]
    exact not_congr ⟨h3 s hs,fun h => h.trans h2⟩
  have h7 := time_mono h2
  have h8 := time_mono h4
  change v * (time d - time c) - pay (p.restrict c d) ≤
    v * (time (probe a b k X) - time (probe a b j X)) - pay (p.restrict (probe a b j X) (probe a b k X))
  rw [he]
  have : v * (time d - time c) ≤ v * (time (probe a b k X) - time (probe a b j X)) :=
    mul_le_mul_of_nonneg_left (by linarith) hv.le
  linarith

lemma restrict_read (a b : Layer) (i : Script) {c d : AxisZ → Layer} (hc : LayerRead c)
    (hd : LayerRead d) :
    Measurable (fun X => Bar.historyReward ((readHistory a b i X).restrict (c X) (d X))) := by
  classical
  simp only [Bar.historyReward,History.restrict,readHistory]
  induction i.2 with
  | nil => exact measurable_const
  | cons e l ih =>
    have he : MeasurableSet {X | c X < (readDecision X e).post ∧ (readDecision X e).post ≤ d X} :=
      (hc.lt (read_post e)).inter ((read_post e).le hd)
    let k (X : AxisZ) := (((l.map (readDecision X)).filter
      fun s => decide (c X < s.post ∧ s.post ≤ d X)).map Bar.actionReward).sum
    have hm : Measurable (fun X => if c X < (readDecision X e).post ∧
        (readDecision X e).post ≤ d X then Bar.actionReward (readDecision default e) + k X else k X) :=
      Measurable.ite he (measurable_const.add ih) ih
    convert! hm using 1
    funext X
    by_cases h : c X < (readDecision X e).post ∧ (readDecision X e).post ≤ d X
    · simp only [List.map_cons,List.filter_cons,h,and_self,decide_true,↓reduceIte,List.sum_cons,k]
      rfl
    · simp only [List.map_cons,List.filter_cons,h,decide_false,Bool.false_eq_true,↓reduceIte,k]

/-- L:tt-repeat tests a measurable event. -/
theorem joined_read (v a s r : ℝ) (A B J : Set ℤ) :
    ∃ E, Shells.Reads (JoinedIn v a s r A B J) E := by
  let x := before a
  let y := before (a+s)
  have key : Visible id (fun X => ∃ i, X ∈ readSet x y i ∧ (readHistory x y i X).start ∈ A ∧
      (readHistory x y i X).finish ∈ B ∧ (∀ j, probe x y j X ∈ Icc x y →
        (readHistory x y i X).site (probe x y j X) ∈ J) ∧
      0 ≤ r ∧ ∀ j k, x ≤ probe x y j X → probe x y k X ≤ y → probe x y j X ≤ probe x y k X →
        cost v ((readHistory x y i X).restrict (probe x y j X) (probe x y k X)) ≤ r) := by
    refine Visible.ex fun i => (Visible.of_meas (readSet_meas x y i)).and
      ((Visible.of_meas ((read_start x y i) (to_countable A).measurableSet)).and
      ((Visible.of_meas ((read_finish x y i) (to_countable B).measurableSet)).and
      ((Visible.all fun j => ?_).and
      ((Visible.const _).and (Visible.all fun j => Visible.all fun k => ?_)))))
    · exact (Visible.of_meas ((probe_read x y j).inside x y)).imp
        (Visible.of_meas ((read_site x y i (probe_read x y j)) (to_countable J).measurableSet))
    · refine (Visible.of_meas ((layer_const x).le (probe_read x y j))).imp
        ((Visible.of_meas ((probe_read x y k).le (layer_const y))).imp
        ((Visible.of_meas ((probe_read x y j).le (probe_read x y k))).imp
        (Visible.of_meas (measurableSet_le (Measurable.sub (measurable_const.mul
          ((probe_read x y k).1.sub (probe_read x y j).1)) ?_) measurable_const))))
      exact (measurable_of_countable (fun n : ℤ => (n:ℝ)/4)).comp
        (restrict_read x y i (probe_read x y j) (probe_read x y k))
  refine key.congr fun X hX => ⟨?_,?_⟩
  · rintro ⟨i,hi,h1,h2,h3,h4⟩
    have hp := readHistory_valid hX hi
    exact ⟨_,hp,h1,h2,(Interior.cyl_confines_iff hX hp).mpr h3,(peak_iff hX hp).mpr h4⟩
  · rintro ⟨p,hp,h1,h2,h3,h4⟩
    obtain ⟨i,hi,rfl⟩ := (readHistory_iff hX).mp hp
    exact ⟨i,hi,h1,h2,(Interior.cyl_confines_iff hX hp).mp h3,(peak_iff hX hp).mp h4⟩

end TetrominoDeposition.Sh.Upright.Repetition
