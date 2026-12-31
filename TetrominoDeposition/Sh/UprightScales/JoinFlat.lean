/-
Le Chen. I4a, following SQ1 Q4. Joining two independent flat intervals, Chapter 20. Use
the selection argument of Ages/RecordPairChoice with the Q0 field. Adapted from
Sh/Scales/JoinFlat.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.CommonLaw
public import TetrominoDeposition.Sh.UprightScales.PathJoin
public import TetrominoDeposition.Ages.FlatJoinLaw

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

private lemma flat_index (w : Window) :
    ∃ f : AnchorField → ℤ, Measurable f ∧
      ∀ X : AnchorField, (∃ i, (X 0 w).1 i = (X 0 w).2 .output 0) →
        (X 0 w).1 (f X) = (X 0 w).2 .output 0 := by
  classical
  let A (i : ℤ) := {X : AnchorField | (X 0 w).1 i = (X 0 w).2 .output 0}
  have hm (i : ℤ) : MeasurableSet (A i) :=
    measurableSet_eq_fun ((measurable_pi_apply i).comp
      (measurable_fst.comp ((measurable_pi_apply w).comp (measurable_pi_apply 0))))
      (read_output 0 w 0)
  obtain ⟨g,hg⟩ := exists_surjective_nat ℤ
  let p (X : AnchorField) (k : ℕ) := X ∈ A (g k) ∨ X ∉ ⋃ i, A i
  have hp (X : AnchorField) : ∃ k, p X k := by
    by_cases h : X ∈ ⋃ i, A i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨k,rfl⟩ := hg i
      exact ⟨k,.inl hi⟩
    exact ⟨0,.inr h⟩
  have h : Measurable fun X => Nat.find (hp X) :=
    measurable_find hp fun k => (hm (g k)).union (MeasurableSet.iUnion hm).compl
  refine ⟨fun X => g (Nat.find (hp X)),(measurable_of_countable g).comp h,?_⟩
  rintro X ⟨i,hi⟩
  exact (Nat.find_spec (hp X)).resolve_right fun hn => hn (mem_iUnion.mpr ⟨i,hi⟩)

private lemma pair_of_flat {n : Counts} (hn : good n) (he : exactDepth n) (w : Window) :
    let V := score (3/4) n full 0 w .output 0
    (∃ i, pairValue (3/4) n w i 0 = V) ∧
    ∀ i, pairValue (3/4) n w i 0 = V → best (3/4) n full w.val.1 w.val.2 i 0 = ↑V := by
  intro V
  obtain ⟨hg,hp,_⟩ := (scoreMaxima (3/4) (by constructor <;> norm_num) n hn full 0 w 0).2 he .output
  constructor
  · obtain ⟨i,a,h,eq⟩ := hg.1
    simp only [EndFixed.start,EndFixed.finish,zero_add] at h
    simp only [zero_mul,add_zero] at eq
    exact ⟨i,by unfold V pairValue; rw [h,eq]; rfl⟩
  intro i h
  unfold pairValue at h
  cases hb : best (3/4) n full w.val.1 w.val.2 i 0 with
  | bot =>
    rw [hb] at h
    change (-1:ℝ) = score (3/4) n full 0 w .output 0 at h
    linarith
  | coe a =>
    rw [hb] at h
    exact congrArg (fun y : ℝ => (y : WithBot ℝ)) (show a = V from h)

/-- A future flat winner chooses the site for the earlier interval. The
earlier score at that site still has its fixed-site law and is independent
of the future score. -/
lemma join_flat (q : AnchorLayer.{u}) (hn : Clocks P N) (p r : Time) :
    ∃ U V : Ω → ℝ, IdentDistrib U (Upright.field N p 0 0) P P ∧
      IdentDistrib V (Upright.field N r 0 0) P P ∧ IndepFun U V P ∧
      ∀ᵐ ω ∂P, U ω + V ω ≤ Upright.field N (p+r) 0 0 ω := by
  let w := initialWindow r
  let Y := fun ω => (fun i u => anchorField (3/4) (N ω) i (moveWindow p u) : AnchorField)
  obtain ⟨f,hf,win⟩ := flat_index w
  let read := fun X : AnchorField => ((X 0 w).2 .output 0,f X)
  have hr : Measurable read := (read_output 0 w 0).prodMk hf
  obtain ⟨hi,hd⟩ := (q.2.2.2.2.2.1 (3/4) (by constructor <;> norm_num) Ω P N hn).1 p
  have law : IdentDistrib Y (fun ω => anchorField (3/4) (N ω)) P P := hd.comp measurable_snd
  let Z := read ∘ Y
  have indep (i : ℤ) : IndepFun (Upright.field N p 0 i) Z P := by
    let past := ℤ → {u : Window // u.val.2 ≤ p} → (ℤ → ℝ) × (EndFixed → ℝ → ℝ)
    let earlier := fun x : Counts × past =>
      (x.2 i ⟨initialWindow p,le_rfl⟩).2 .output 0
    have h : Measurable earlier :=
      (measurable_pi_apply (0:ℝ)).comp ((measurable_pi_apply EndFixed.output).comp
        (measurable_snd.comp ((measurable_pi_apply (⟨initialWindow p,le_rfl⟩ :
          {u : Window // u.val.2 ≤ p})).comp ((measurable_pi_apply i).comp measurable_snd))))
    exact hi.comp h (hr.comp measurable_snd)
  obtain ⟨hu,hv⟩ := Ages.Diagram.flat_selected (Z := Z) (hr.comp_aemeasurable law.aemeasurable_fst)
    (score_law q hn p 0) indep
  refine ⟨_,_,hu,law.comp (read_output 0 w 0),hv,?_⟩
  filter_upwards [q.1.2 Ω P N hn] with ω h
  let W := moveWindow p w
  obtain ⟨ex,atSite⟩ := pair_of_flat h.1 h.2 W
  have existsSite : ∃ i, (Y ω 0 w).1 i = (Y ω 0 w).2 .output 0 := by
    obtain ⟨i,hi'⟩ := ex
    change ∃ i, pairValue (3/4) (N ω) W (0+i) 0 = score (3/4) (N ω) full 0 W .output 0
    exact ⟨i,by rwa [zero_add]⟩
  have picked := win (Y ω) existsSite
  change pairValue (3/4) (N ω) W (0+f (Y ω)) 0 = score (3/4) (N ω) full 0 W .output 0 at picked
  rw [zero_add] at picked
  have hbest := atSite _ picked
  have hw : W.val.1 = p := add_zero p
  rw [hw] at hbest
  change score (3/4) (N ω) full (f (Y ω)) (initialWindow p) .output 0 +
    score (3/4) (N ω) full 0 W .output 0 ≤ score (3/4) (N ω) full 0 (initialWindow (p+r)) .output 0
  rw [flat_score_eq_run h.1, flat_score_eq_run h.1]
  exact flat_extend h.1 (le_add_of_nonneg_right (bot_le : (0:Time) ≤ r)) hbest.ge

end TetrominoDeposition.Sh.UprightScales
