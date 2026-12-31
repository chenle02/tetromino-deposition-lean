/-
Le Chen. An independent middle word at a moving cut. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.WordIndep
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ring.SpeedGaps

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Countable E] [MeasurableSingletonClass E] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The prefix U and suffix W are read from independent records. The
middle V originally belongs to one of these records. Replace just V
by a third copy, using independence within the original record. -/
lemma fresh {U V W : Ω → E} (mu : Measurable U) (mv : Measurable V) (mw : Measurable W)
    (left : Bool) (hi : IndepFun (if left then U else W) V P) :
    IdentDistrib (fun p : (Ω × Ω) × Ω => (U p.1.1, W p.1.2, V p.2))
      (fun p : Ω × Ω => (U p.1, W p.2, V (if left then p.1 else p.2)))
      ((P.prod P).prod P) (P.prod P) := by
  let X := fun p : (Ω × Ω) × Ω => (U p.1.1, W p.1.2, V p.2)
  let Y := fun p : Ω × Ω => (U p.1, W p.2, V (if left then p.1 else p.2))
  have mx : Measurable X :=
    (mu.comp (measurable_fst.comp measurable_fst)).prodMk
      ((mw.comp (measurable_snd.comp measurable_fst)).prodMk (mv.comp measurable_snd))
  have my : Measurable Y := by
    have hm : Measurable (fun p : Ω × Ω => if left then p.1 else p.2) := by
      cases left
      · exact measurable_snd
      · exact measurable_fst
    exact (mu.comp measurable_fst).prodMk ((mw.comp measurable_snd).prodMk (mv.comp hm))
  refine ⟨mx.aemeasurable, my.aemeasurable, Measure.ext_of_singleton ?_⟩
  rintro ⟨u,w,v⟩
  rw [Measure.map_apply mx (measurableSet_singleton _),
    Measure.map_apply my (measurableSet_singleton _)]
  have hx : X ⁻¹' {(u,w,v)} = ((U ⁻¹' {u}) ×ˢ (W ⁻¹' {w})) ×ˢ (V ⁻¹' {v}) := by
    ext p
    simp [X, and_assoc]
  rw [hx, Measure.prod_prod, Measure.prod_prod]
  cases left
  · have hy : Y ⁻¹' {(u,w,v)} = (U ⁻¹' {u}) ×ˢ ((W ⁻¹' {w}) ∩ (V ⁻¹' {v})) := by
      ext p
      simp [Y]
    rw [hy, Measure.prod_prod, indepFun_iff_measure_inter_preimage_eq_mul.mp
      (show IndepFun W V P from hi) _ _ (measurableSet_singleton w) (measurableSet_singleton v),
      mul_assoc]
  · have hy : Y ⁻¹' {(u,w,v)} = ((U ⁻¹' {u}) ∩ (V ⁻¹' {v})) ×ˢ (W ⁻¹' {w}) := by
      ext p
      simp [Y, and_assoc, and_comm]
    rw [hy, Measure.prod_prod, indepFun_iff_measure_inter_preimage_eq_mul.mp
      (show IndepFun U V P from hi) _ _ (measurableSet_singleton u) (measurableSet_singleton v),
      mul_right_comm]

/-- Integrate the conditional gain with the same exterior on each side.
Integrability on three copies follows from the two actual cut scores. -/
lemma advance {U V Z W : Ω → E}
    (mu : Measurable U) (mv : Measurable V) (mz : Measurable Z) (mw : Measurable W)
    (hl : IndepFun U V P) (hr : IndepFun W Z P)
    (F : E → E → E → ℝ) {g : ℝ}
    {before after : Ω × Ω → ℝ}
    (ib : Integrable before (P.prod P)) (ia : Integrable after (P.prod P))
    (eb : (fun p : Ω × Ω => F (U p.1) (W p.2) (Z p.2)) =ᵐ[P.prod P] before)
    (ea : (fun p : Ω × Ω => F (U p.1) (W p.2) (V p.1)) =ᵐ[P.prod P] after)
    (gain : ∀ a b, g ≤ (∫ z, F a b (V z) ∂P) - ∫ z, F a b (Z z) ∂P) :
    g ≤ (∫ p, after p ∂P.prod P) - ∫ p, before p ∂P.prod P := by
  let Q := P.prod P
  let A := fun p : (Ω × Ω) × Ω => F (U p.1.1) (W p.1.2) (V p.2)
  let B := fun p : (Ω × Ω) × Ω => F (U p.1.1) (W p.1.2) (Z p.2)
  let φ := fun q : E × E × E => F q.1 q.2.1 q.2.2
  have hφ : Measurable φ := measurable_of_countable _
  have ha : IdentDistrib A after (Q.prod P) Q :=
    ((fresh mu mv mw true hl).comp hφ).trans (IdentDistrib.of_ae_eq
      ((fresh mu mv mw true hl).comp hφ).aemeasurable_snd ea)
  have hb : IdentDistrib B before (Q.prod P) Q :=
    ((fresh mu mz mw false hr).comp hφ).trans (IdentDistrib.of_ae_eq
      ((fresh mu mz mw false hr).comp hφ).aemeasurable_snd eb)
  have ha' := ha.integrable_iff.mpr ia
  have hb' := hb.integrable_iff.mpr ib
  rw [← ha.integral_eq, ← hb.integral_eq, integral_prod _ ha', integral_prod _ hb',
    ← integral_sub ha'.integral_prod_left hb'.integral_prod_left]
  calc
    g = ∫ _ : Ω × Ω, g ∂Q := by simp
    _ ≤ _ := integral_mono (integrable_const g)
      (ha'.integral_prod_left.sub hb'.integral_prod_left)
      (fun p => gain (U p.1) (W p.2))

end TetrominoDeposition.Ring.SpeedGaps
