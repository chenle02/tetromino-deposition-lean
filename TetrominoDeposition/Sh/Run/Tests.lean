/-
Le Chen. P:sh-chord A2, Chapter 20. General marks. Adapted from Cell/IncomingChoice, LinkTests
and LinkWinner.
-/
module

public import TetrominoDeposition.Cell.VelocityRunClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Run

open Graphical Cell Cell.Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C K L : ℝ}

def winner (N : Ω → Counts) (M : Ω → Marks) (u d : Time) (y : ℤ) (p : ℝ) (ω : Ω) :=
  y+(observe .output p d y (readScores (resumeAt u (N ω,M ω)))).2

lemma winner_fresh (hc : Inputs μ P N M) (u d : Time) (y : ℤ) (p : ℝ) :
    IndepFun (winner N M u d y p) (atCut u ∘ recordOf N M) P ∧
    Measurable (winner N M u d y p) := by
  let f : Catalogue → ℤ := fun r => y+(observe .output p d y (readScores r)).2
  have hm : Measurable f := measurable_const.add ((observe_meas .output p d y).snd.comp scores_meas)
  exact ⟨(cut_inputs hc u).1.symm.comp hm measurable_id,
    hm.comp ((resume_meas u).comp (record_meas hc))⟩

lemma later_law [IsProbabilityMeasure μ] (hc : Inputs μ P N M) (u d : Time) (y : ℤ) (p : ℝ) :
    IdentDistrib (fun ω => laterValue (N ω) (M ω) u d y p)
      (scoreFromZero N M .output p y d) P P :=
  (field_split hc u).2.comp (observe_meas .output p d y).fst

def errorAt (N : Ω → Counts) (M : Ω → Marks) (v : ℝ → ℝ) (u d : Time)
    (y : ℤ) (w : ℝ) (ω : Ω) :=
  laterValue (N ω) (M ω) u d y w - (d:ℝ)*v w

def badTests (N : Ω → Counts) (M : Ω → Marks) (v : ℝ → ℝ) (u d : Time)
    (y : ℤ) (e : ℝ) (U : Finset ℝ) :=
  ⋃ w ∈ U, {ω | e < |errorAt N M v u d y w ω|}

def Tests (P : Measure Ω) (N : Ω → Counts) (M : Ω → Marks) (V e B D : ℝ) :=
  ∀ d : Time, 1 ≤ (d:ℝ) → (d:ℝ) ≤ B → ∀ w : ℝ, |w| ≤ V+1 →
    ∀ y : ℤ, P.real {ω | e < |scoreFromZero N M .output w y d ω - (d:ℝ) * velocity P N M w|} ≤ D

lemma test_bound [IsProbabilityMeasure μ] (hc : Inputs μ P N M) (hf : Tests P N M V e B D)
    (hd : 1 ≤ (d:ℝ)) (hB : (d:ℝ) ≤ B) (u : Time) (y : ℤ)
    {U : Finset ℝ} (hu : ∀ w ∈ U, |w| ≤ V+1) :
    P.real (badTests N M (velocity P N M) u d y e U) ≤ U.card*D := by
  let v := velocity P N M
  unfold badTests
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun w hw => ?_
  have hm : MeasurableSet {z : ℝ | e < |z - (d:ℝ)*v w|} :=
    measurableSet_lt measurable_const (show Measurable (fun z : ℝ => |z - (d:ℝ)*v w|) by fun_prop)
  have he := (later_law hc u d y w).measure_mem_eq hm
  refine le_trans (le_of_eq ?_) (hf d hd hB w (hu w hw) y)
  exact congrArg ENNReal.toReal he

omit [MeasurableSpace Ω] in
lemma passed {ω : Ω} {U : Finset ℝ} (hs : ω ∉ badTests N M v u d y e U)
    (hw : w ∈ U) : |errorAt N M v u d y w ω| ≤ e :=
  le_of_not_gt fun h => hs (mem_biUnion hw h)

lemma winner_score (hc : Inputs μ P N M) (u d : Time) (y : ℤ)
    (p : ℝ) (U : Finset ℝ) (e : ℝ) :
    let v := velocity P N M
    let J := winner N M u d y p
    ∀ᵐ ω ∂P, ω ∉ badTests N M v u d y e (insert p U) →
      ∃ k ∈ weightsAt (N ω) (M ω) u (u+d) (J ω) y,
        (d:ℝ)*v p-e ≤ (k:ℝ)+p*((J ω:ℝ)-y) ∧
        ∀ w ∈ U, (k:ℝ)+w*((J ω:ℝ)-y) ≤ (d:ℝ)*v w+e := by
  intro v J
  filter_upwards [search_event hc.1] with ω hn hs
  obtain ⟨k,hk,hk',hw⟩ := chosen_weight hn.1 hn.2 (M ω) u d y p
  refine ⟨k,hk,?_,?_⟩
  · rw [show (k:ℝ)+p*((J ω:ℝ)-y) = _ from hk']
    have h := (abs_le.mp (passed hs (Finset.mem_insert_self _ _))).1
    unfold errorAt at h
    linarith only [h]
  intro w hw'
  refine (hw w).trans ?_
  exact sub_le_iff_le_add'.mp
    (abs_le.mp (passed hs (Finset.mem_insert_of_mem hw'))).2

lemma four_bound [IsProbabilityMeasure μ] (hc : Inputs μ P N M) (hf : Tests P N M V e B D)
    (hd : 1 ≤ (d:ℝ)) (hB : (d:ℝ) ≤ B) (u : Time) (y : ℤ)
    {U : Finset ℝ} (hu : ∀ w ∈ U, |w| ≤ V+1) (hU : U.card ≤ 3)
    (hp : p ∈ Icc (-V) V) (hD : 0 ≤ D) :
    P.real (badTests N M (velocity P N M) u d y e (insert p U)) ≤ 4*D := by
  have hi : ∀ w ∈ insert p U, |w| ≤ V+1 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact (abs_le.mpr hp).trans (by linarith)
    exact hu w hw
  have hj : (insert p U).card ≤ 4 := (Finset.card_insert_le _ _).trans (by omega)
  exact (test_bound hc hf hd hB u y hi).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hD)

end TetrominoDeposition.Sh.Link.Run
