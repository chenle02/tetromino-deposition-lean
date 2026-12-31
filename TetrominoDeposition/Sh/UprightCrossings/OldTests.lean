/-
Le Chen. T:sh-order, I13e–g. D1. Pullback of a single slab test, including both
endpoints. Book, Chapter 20. Adapts Sh.AnchorCrossings.OldTests.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.ClockSupply
public import TetrominoDeposition.Sh.UprightCrossings.Cover
public import TetrominoDeposition.Sh.UprightCrossings.Geometry
public import TetrominoDeposition.Shells.Lines.Inputs

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree Allowed)

open Variables (Scales)
open Diameter (Region)
open Filter
open scoped ENNReal

open Lines (Coupled)
namespace Panels
variable {p : Panels} {ι V : Type} [MeasurableSpace V] {Θ : Measure (ι → Clock)}
  [IsProbabilityMeasure Θ] {ν : Measure V} [IsProbabilityMeasure ν]
  {μ : Measure AxisZ} [IsProbabilityMeasure μ] {ε : ℝ} {Φ : ℝ → ℝ → ℝ}
  {q C u : ℝ} {k : ℕ}

omit [IsProbabilityMeasure Θ] [IsProbabilityMeasure ν] in
/-- The cost event can be read on a dominated output law.
The full-clock density is charged before restricting any inputs. -/
lemma slab_cover {a T B : ℝ} (h : SlabLaw μ p.S p.v Φ q C k) (hq : Quiet μ)
    (ht : p.S.t₀ ≤ T) (ht' : 0 ≤ T) (y : ℤ) (hu : 1 ≤ u)
    (hlo : p.a ≤ a) (hhi : a+T ≤ p.a+p.d*p.r)
    {F : (ι → Clock) × V → Clock} (hm : Measurable F)
    (hl : ∀ X Y, p.Same X Y → ∀ x, Agree p.band (F (X,x)).1 (F (Y,x)).1)
    (hd : (Θ.prod ν).map (fun w => (F w).1) ≤ ENNReal.ofReal B • μ)
    (hb : 0 ≤ B) :
    p.Cover Θ ν (B*(C*Real.exp (-u))) (fun X x =>
      (∀ z, ¬ Launch (F (X,x)).1 a z ∧ ¬ Launch (F (X,x)).1 (a+T) z) ∧
      Marked a (a+T) (F (X,x)).1 ∧
      Parts.Comparison p.S p.v Φ q C k a T y u (F (X,x)).1) := by
  obtain ⟨E,hE,hL,hP,hX⟩ := h.test (a := a) hq ht ht' y hu
  let f := fun w => (F w).1
  have hf : Measurable f := measurable_subtypeVal.comp hm
  refine ⟨f ⁻¹' E,hf hE,?_,fun X Y ha x => ?_,fun X x => hX _ (F _).2⟩
  · have hx : (Θ.prod ν) (f ⁻¹' Eᶜ) ≤ ENNReal.ofReal B * μ Eᶜ := by
      rw [← Measure.map_apply hf hE.compl]
      exact hd _
    have hh := ENNReal.toReal_mono (by finiteness) hx
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hP hb)
  · exact Iff.of_eq (Lines.local_mono (R := p.band) hL hlo hhi subset_rfl _ _
      (F (X,x)).2 (F (Y,x)).2 (hl X Y ha x))

lemma face_first (p : Panels) : p.face 0 = p.a := by simp [face]

lemma face_plus (p : Panels) (j n : ℕ) : p.face (j+n) = p.face j + n*p.s := by
  simp only [face,Nat.cast_add]
  ring

omit [IsProbabilityMeasure Θ] in
lemma old_slab (h : SlabLaw μ p.S p.v Φ q C k) (hq : Quiet μ)
    (hΘ : Coupled Θ μ p.core) (i : ι) (hu : 1 ≤ u)
    (hs : 0 < p.s) (hk : 0 < p.K) {j n : ℕ} (hn : j+n ≤ p.K)
    (ht : p.S.t₀ ≤ n*p.s) (y : ℤ) :
    p.Cover Θ ν (C*Real.exp (-u)) (fun X _ =>
      (∀ z, ¬ Launch (X i).1 (p.face j) z ∧ ¬ Launch (X i).1 (p.face (j+n)) z) ∧
      Marked (p.face j) (p.face (j+n)) (X i).1 ∧
      Parts.Comparison p.S p.v Φ q C k (p.face j) (n*p.s) y u (X i).1) := by
  have ha : p.a ≤ p.face j := p.face_first ▸ (face_mono hs).monotone (Nat.zero_le j)
  have hb : p.face j+n*p.s ≤ p.a+p.d*p.r := by
    rw [← face_plus,← face_end (p := p) hk]
    exact (face_mono hs).monotone hn
  have hv : Measurable (fun Z : ι → Clock => (Z i).1) :=
    measurable_subtypeVal.comp (measurable_pi_apply i)
  have hd : (Θ.prod ν).map (fun w => (w.1 i).1) ≤ ENNReal.ofReal 1 • μ := by
    rw [ENNReal.ofReal_one,one_smul,← hΘ.marginal i]
    change ((Θ.prod ν).map ((fun X : ι → Clock => (X i).1) ∘ Prod.fst)) ≤ _
    rw [← Measure.map_map hv measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  have H := slab_cover h hq ht (by positivity) y hu ha hb
    (F := fun w : (ι → Clock) × V => w.1 i)
    ((measurable_pi_apply i).comp measurable_fst) (fun _ _ h _ => h i) hd zero_le_one
  rw [one_mul] at H
  rw [face_plus]
  exact H

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
