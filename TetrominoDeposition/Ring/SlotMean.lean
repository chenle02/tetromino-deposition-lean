/-
Le Chen. Average one proposal at a time, independently of all later slots. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ProgramLaw
public import TetrominoDeposition.Ring.Prize

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {M : ℕ} [NeZero M] {μ : Measure Mark} [IsProbabilityMeasure μ] {θ : unitInterval}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → ℕ → Slot M}

instance slotProbability (M : ℕ) [NeZero M] (θ : unitInterval)
    (μ : Measure Mark) [IsProbabilityMeasure μ] : IsProbabilityMeasure (slotLaw M θ μ) := by
  unfold slotLaw
  infer_instance

lemma fill_meas (A : Set (ZMod M)) (p : Program M)
    (F : List (Letter M) → ℝ) : Measurable (fun z => F (fill A p z)) := by
  induction p generalizing F with
  | nil => exact measurable_const (a := F [])
  | cons a p ih =>
    cases a with
    | some w => exact ih (fun r => F (w ++ r))
    | none =>
      let G := fun q : Slot M × (ℕ → Slot M) => F (emit A q.1 ++ fill A p q.2)
      have mg : Measurable G := measurable_from_prod_countable_right fun a =>
        ih (fun r => F (emit A a ++ r))
      have mh : Measurable (fun z : ℕ → Slot M => (z 0,fun k => z (k+1))) :=
        (measurable_pi_apply 0).prodMk (Measurable.of_eval fun k => measurable_pi_apply (k+1))
      exact mg.comp mh

lemma range_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → ℝ} (hm : Measurable F) (hb : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1) :
    Integrable F P := by
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (hb ω).1]
  exact (hb ω).2

omit [IsProbabilityMeasure μ] in
lemma slot_mean (h : IID P (slotLaw M θ μ) Z) (A : Set (ZMod M)) (p : Program M)
    (F : List (Letter M) → ℝ) (hb : ∀ w, 0 ≤ F w ∧ F w ≤ 1) :
    (∫ ω, F (fill A (none::p) (Z ω)) ∂P) =
      ∫ a, ∫ ω, F (emit A a ++ fill A p ((later 1 ∘ Z) ω)) ∂P ∂slotLaw M θ μ := by
  let R := later 1 ∘ Z
  let G := fun a r => F (emit A a ++ fill A p r)
  have hi : IndepFun (fun ω => Z ω 0) R P :=
    (h.strip 1).comp (measurable_pi_apply 0) measurable_id
  have mg (a : Slot M) : Measurable (G a) := fill_meas A p (fun w => F (emit A a ++ w))
  have m : Measurable (uncurry G) := measurable_from_prod_countable_right mg
  have hr : Measurable R := (h.later 1).1
  have he := independent_average h.1.eval (hasLaw_map (hr.aemeasurable (μ := P))) hi
    m (fun _ _ => hb _)
  rw [(h.2.2 0).map_eq] at he
  have eq (z : ℕ → Slot M) : (fun k => z (k+1)) = later 1 z :=
    funext fun k => congrArg z (Nat.add_comm _ _)
  simp only [fill,eq]
  refine he.trans ?_
  exact integral_congr_ae (Eventually.of_forall fun a =>
    integral_map hr.aemeasurable (mg a).aestronglyMeasurable)

end TetrominoDeposition.Ring
