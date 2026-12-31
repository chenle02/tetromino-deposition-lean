/-
Le Chen. T:line-variance (c). Measurable versions of the test, the decisions, the stop
and the count. They agree with the definitions on every good history.
-/
module

public import TetrominoDeposition.EveryJar.Stopped.Decisions
public import TetrominoDeposition.Cell.SelectedBox

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.EveryJar

open Graphical Cell Cell.Retention Ancestry

variable {X : JarHistory} {T : Time} {J : List Slot} {z : Slot} {Λ : Finset ℤ}
  {x : TrialField}

def jarReadSlot (T : Time) (z : Slot) (a : JarHistory × Bits) : Bool :=
  (eligible_reader T).choose ((jarMasked a.1 a.2 true, stamp (candidates a.1.1) T z),
    z.1, a.1.2 z)

lemma jarReadSlot_meas (T : Time) (z : Slot) : Measurable (jarReadSlot T z) :=
  (eligible_reader T).choose_spec.1.comp
    (((jarMaskReaders true).prodMk
      ((stamp_measurable candidates_meas T z).comp measurable_fst.fst)).prodMk
        (measurable_const.prodMk measurable_fst.snd.eval))

lemma jarReadSlot_eq (h : chronology Λ 0 T X.1 J) (hX : good X.1) (hz : z ∈ J) (K : Bits) :
    jarReadSlot T z (X, K) = jarSlot T X K z := by
  have ht : stamp (candidates X.1) T z ≤ T := arrival_horizon _ _ _ _
  refine ((eligible_reader T).choose_spec.2 _ (jarMasked_good hX K true) _ ht z.1 (X.2 z)).trans ?_
  rw [jarSlot, jarTest, (h.time hX hz).2.2]

abbrev JarTrial := JarHistory × TrialField

def jarReadRule (T : Time) (J : List Slot) (a : JarTrial) (z : Slot) : Retention.Rule :=
  fun l => jarReadSlot T z (a.1, writeMask J (exteriorMask J (keepMask a.2)) l.reverse)

lemma jarReadRule_meas (T : Time) (J : List Slot) (z : Slot) (l : List Bool) :
    Measurable fun a => jarReadRule T J a z l :=
  (jarReadSlot_meas T z).comp (measurable_fst.prodMk
    ((write_meas J l.reverse).comp ((outside_meas J).comp (keep_meas.comp measurable_snd))))

def jarReadRun (δ : unitInterval) (T : Time) (J : List Slot) (a : JarTrial) : State :=
  run δ true (J.map (jarReadRule T J a)) initial (J.map a.2)

lemma jarReadRun_eq (h : chronology Λ 0 T X.1 J) (hX : good X.1) (δ : unitInterval)
    (x : TrialField) : jarReadRun δ T J (X, x) = jarDecision δ T X J x := by
  let K := exteriorMask J (keepMask x)
  have he : J.map (jarReadRule T J (X, x)) = J.map (jarRule T X J K) :=
    List.map_congr_left fun z hz => funext fun l =>
      jarReadSlot_eq h hX hz (writeMask J K l.reverse)
  exact congrArg (fun R => run δ true R initial (J.map x)) he

def jarReadChanged (δ : unitInterval) (T : Time) (J : List Slot) (a : JarTrial) : Bits :=
  writeMask J (exteriorMask J (keepMask a.2)) (jarReadRun δ T J a).past.reverse

def jarReadStopped (δ : unitInterval) (T : Time) (J : List Slot) (a : JarTrial) : Bool :=
  decide (2 ≤ (jarReadRun δ T J a).density)

lemma jarReadChanged_meas (δ : unitInterval) (T : Time) (J : List Slot) :
    Measurable (jarReadChanged δ T J) :=
  measurable_run (E := jarReadRule T J) (jarReadRule_meas T J) (Y := Prod.snd) measurable_snd
    δ J initial (fun b a => writeMask J (exteriorMask J (keepMask a.2)) b.past.reverse)
    (fun _ => (write_meas J _).comp ((outside_meas J).comp (keep_meas.comp measurable_snd)))

lemma jarReadStopped_meas (δ : unitInterval) (T : Time) (J : List Slot) :
    Measurable (jarReadStopped δ T J) :=
  measurable_run (E := jarReadRule T J) (jarReadRule_meas T J) (Y := Prod.snd) measurable_snd
    δ J initial (fun b _ => decide (2 ≤ b.density)) (fun _ => measurable_const)

def jarReadCount (T : Time) (J : List Slot) (a : JarTrial) : ℕ :=
  (J.filter fun z => jarReadSlot T z (a.1, keepMask a.2)).length

lemma jarReadCount_meas (T : Time) (J : List Slot) : Measurable (jarReadCount T J) := by
  induction J with
  | nil => exact measurable_const
  | cons z J ih =>
    have hm : Measurable fun a : JarTrial => jarReadSlot T z (a.1, keepMask a.2) :=
      (jarReadSlot_meas T z).comp (measurable_fst.prodMk (keep_meas.comp measurable_snd))
    have he : jarReadCount T (z :: J) = fun a : JarTrial =>
        if jarReadSlot T z (a.1, keepMask a.2) = true then jarReadCount T J a + 1
        else jarReadCount T J a := by
      funext a
      simp only [jarReadCount, List.filter_cons]
      split <;> simp
    rw [he]
    exact Measurable.ite (measurableSet_eq_fun hm measurable_const) (ih.add measurable_const) ih

lemma jarSelect_meas {E : Type*} [MeasurableSpace E] (Λ : Finset ℤ) (T : Time)
    {f : List Slot → JarTrial → E} (hf : ∀ J, Measurable (f J)) :
    Measurable fun a : JarTrial => f (readBox Λ 0 T a.1.1) a := by
  let : MeasurableSpace (List Slot) := ⊤
  let : MeasurableSingletonClass (List Slot) := ⟨fun _ => trivial⟩
  have hm : Measurable (readBox Λ 0 T) := measurable_to_countable' (readBox_meas Λ 0 T)
  have hg : Measurable fun a : List Slot × JarTrial => f a.1 a.2 :=
    measurable_from_prod_countable_right hf
  exact hg.comp ((hm.comp measurable_fst.fst).prodMk measurable_id)

/-- The versions agree with the definitions in every box of a good history. -/
lemma jarRead_box (hX : good X.1) (Λ : Finset ℤ) (T : Time) (δ : unitInterval) (x : TrialField) :
    let J := readBox Λ 0 T X.1
    jarReadChanged δ T J (X, x) = jarChanged δ T X J x ∧
    jarReadStopped δ T J (X, x) = jarStopped δ T X J x ∧
    jarReadCount T J (X, x) = jarEligibleCount T X J x := by
  intro J
  have h : chronology Λ 0 T X.1 J := (readBox_spec hX Λ 0 T _).mpr rfl
  have hr := jarReadRun_eq h hX δ x
  refine ⟨by rw [jarReadChanged, hr, jarChanged], by rw [jarReadStopped, hr, jarStopped], ?_⟩
  exact congrArg List.length (List.filter_congr fun z hz => jarReadSlot_eq h hX hz _)

variable {μ : Measure Mark} [IsProbabilityMeasure μ] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Marks}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma jarTrial_meas (h : Inputs μ P N B) :
    Measurable fun p : Ω × TrialField => (((N p.1, B p.1), p.2) : JarTrial) :=
  ((h.1.1.prodMk h.2.1).comp measurable_fst).prodMk measurable_snd

omit [IsProbabilityMeasure μ] in
lemma jarTrial_good (h : Inputs μ P N B) (δ : unitInterval) :
    ∀ᵐ p ∂P.prod (fieldLaw δ), good (N p.1) :=
  Measure.quasiMeasurePreserving_fst.ae (depth_and_good h.1).2

omit [IsProbabilityMeasure μ] in
lemma jarCount_aemeas (h : Inputs μ P N B) (Λ : Finset ℤ) (δ : unitInterval) (T : Time) :
    AEMeasurable (fun p : Ω × TrialField =>
      (jarEligibleCount T (N p.1, B p.1) (readBox Λ 0 T (N p.1)) p.2 : ℝ≥0∞))
      (P.prod (fieldLaw δ)) := by
  have hm := (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
    ((jarSelect_meas Λ T (jarReadCount_meas T)).comp (jarTrial_meas h))
  refine hm.aemeasurable.congr ?_
  filter_upwards [jarTrial_good h δ] with p hp
  exact congrArg Nat.cast (jarRead_box (X := (N p.1, B p.1)) hp Λ T δ p.2).2.2

end TetrominoDeposition.EveryJar
