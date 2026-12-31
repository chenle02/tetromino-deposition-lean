/-
Le Chen. I4a, following SQ1 Q4c. Independent choices from the counts after a cut. Adapted
for the anchor field from this project's Ages modules, SteerChoice, TestField and PickedCost.
Adapted from Sh/Scales/SteerFresh.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.SteerPass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe v

namespace Diagram

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {a s D w k K u z : ℝ} {f : Counts → ℤ}

def record (X : Diagram Ω) (s : ℝ) (ω : Ω) := Control.stop (X.physical s) (X.N ω)

def nextRecord (X : Diagram Ω) (a : ℝ) (ω : Ω) : Counts × AnchorField :=
  ((fun i t => X.N ω i (X.physical a + t) - X.N ω i (X.physical a)),X.future a ω)

def chosen (X : Diagram Ω) (f : Counts → ℤ) (a s : ℝ) (ω : Ω) : ℤ :=
  f (Control.stop (X.physical s) (X.nextRecord a ω).1)

def GoodStart (X : Diagram Ω) (k K u s D w : ℝ) (Y : Ω → ℤ) : Prop :=
  Integrable (fun ω => (Y ω:ℝ)) X.law ∧
    ∀ z : ℝ, 1 ≤ z → X.law.real
      {ω | z*w < |(Y ω:ℝ)| ∨ ω ∈ X.failure 0 s u (z*D) (Y ω) 0} ≤ K*Real.exp (-k*z)

lemma next_law (h : LineInput.{v}) (X : Diagram Ω) (a : ℝ) :
    IdentDistrib (X.nextRecord a) (fun ω => (X.N ω,anchorField (3/4) (X.N ω))) X.law X.law :=
  ((h.1.2.2.2.2.2.1 (3/4) (by constructor <;> norm_num) Ω X.law X.N X.clocks).1 (X.physical a)).2

lemma chosen_law (h : LineInput.{v}) (X : Diagram Ω) (a s : ℝ) (hf : Measurable f) :
    IdentDistrib (X.chosen f a s) (f ∘ X.record s) X.law X.law :=
  (next_law h X a).comp (hf.comp ((Control.stop_meas (X.physical s)).comp measurable_fst))

lemma chosen_indep (h : LineInput.{v}) (X : Diagram Ω) (a s : ℝ) (hf : Measurable f) :
    IndepFun (X.past a) (X.chosen f a s) X.law := by
  have hi := ((h.1.2.2.2.2.2.1 (3/4) (by constructor <;> norm_num) Ω X.law X.N X.clocks).1 (X.physical a)).1
  let pastField := ℤ → {w : Window // w.val.2 ≤ X.physical a} → (ℤ → ℝ) × (EndFixed → ℝ → ℝ)
  let read := fun A : Counts × pastField => (fun z w => A.2 z (clip (X.physical a) w) : AnchorField)
  have mr : Measurable read :=
    Measurable.of_eval fun z => Measurable.of_eval fun w =>
      (measurable_pi_apply (clip (X.physical a) w)).comp ((measurable_pi_apply z).comp measurable_snd)
  exact hi.comp mr (hf.comp ((Control.stop_meas (X.physical s)).comp measurable_fst))

lemma chosen_loss (h : LineInput.{v}) (hk : X.KernelInput) (a : ℝ)
    (hf : Measurable f) (hg : X.GoodStart k K u s D w (f ∘ X.record s)) (hz : 1 ≤ z) :
    X.law.real {ω | ω ∉ X.success a s u (z*D) (X.chosen f a s ω) 0} ≤
      K * Real.exp (-k*z) := by
  let q := initialWindow (X.physical s)
  let Y := fun A : Counts × AnchorField => f (Control.stop (X.physical s) A.1)
  let b := fun A : Counts × AnchorField => (A.2 0 q).1 (Y A)
  have hy : Measurable Y := hf.comp ((Control.stop_meas _).comp measurable_fst)
  have hb : Measurable b :=
    (measurable_from_prod_countable_right (f := fun A : ℤ × (Counts × AnchorField) =>
      (A.2.2 0 q).1 A.1) (fun _ => measurable_snd.eval.eval.fst.eval)).comp
        (hy.prodMk measurable_id)
  let E := {A | ¬(0 ≤ b A ∧ s*X.speed u-z*D ≤ b A+u*(Y A:ℝ))}
  have hy' : Measurable fun A => (Y A:ℝ) := (measurable_of_countable _).comp hy
  have he : MeasurableSet E := ((measurableSet_le measurable_const hb).inter
    (measurableSet_le measurable_const (hb.add (measurable_const.mul hy')))).compl
  have e := (next_law h X a).measure_mem_eq he
  refine le_trans ?_ (hg.2 z hz)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine le_trans ?_ (e.le.trans ?_)
  · apply measure_mono_ae
    filter_upwards [hk.1] with ω hω
    simp only [mem_ofPred_eq,success_check hω.1,mem_preimage,E,b,Y,nextRecord,chosen,
      future,anchorField,q,slab,zero_add,Int.cast_zero,sub_zero]
    exact id
  · apply measure_mono_ae
    filter_upwards [hk.1] with ω hω h'
    refine Or.inr ?_
    simpa only [mem_ofPred_eq,mem_preimage,E,b,Y,anchorField,q,zero_add,failure,mem_compl_iff,
      success_check hω.1,X.slab_zero,Int.cast_zero,sub_zero,comp_apply,record] using h'

lemma picked_cost {Z : Ω → ℤ} {g : ℤ → ℝ} {A : ℤ → Set Ω} (hz : AEMeasurable Z X.law)
    (hs : IndepFun (X.past a) Z X.law) (ha : ∀ i, X.Reads (X.past a) (A i))
    (hi : Integrable (fun ω => g (Z ω)) X.law)
    (hp : ∀ i, X.law.real (A i) ≤ g i) :
    X.law.real {ω | ω ∈ A (Z ω)} ≤ ∫ ω, g (Z ω) ∂X.law := by
  refine Ages.Diagram.real_cover (A := fun i => A i ∩ {ω | Z ω = i}) ?_ ?_
    (Control.site_cost_sum hz hi)
  · exact Eventually.of_forall fun ω hω => ⟨_,hω,rfl⟩
  intro i
  obtain ⟨U,hU,hu⟩ := ha i
  have he : X.law.real (A i ∩ {ω | Z ω = i}) = X.law.real (A i) * X.law.real {ω | Z ω = i} := by
    unfold Measure.real
    have hx : {ω | Z ω = i} =ᵐ[X.law] Z ⁻¹' {i} := Eventually.of_forall fun _ => Iff.rfl
    rw [measure_congr (hu.inter hx),measure_congr hu]
    exact (congrArg ENNReal.toReal
      (hs.measure_inter_preimage_eq_mul _ _ hU (measurableSet_singleton i))).trans ENNReal.toReal_mul
  rw [he,mul_comm]
  exact mul_le_mul_of_nonneg_left (hp i) measureReal_nonneg

end Diagram

end TetrominoDeposition.Sh.UprightScales.Path
