/-
Le Chen. The fresh variables are independent as whole strip vectors. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripSiblingsJoint
public import TetrominoDeposition.Cell.StripSquaresClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripSiblings

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {n : ℕ}

lemma independent (X : Fin n → Film → Film → Film)
    (hx : ∀ i, MeasurePreserving (uncurry (X i)) (ρ.prod ρ) ρ)
    (D : Fin n → ℤ → Film → ℝ) (hd : ∀ k i, Measurable (D k i)) (f : Film) :
    iIndepFun (fun k (g : Fin n → Film) i => D k i (X k f (g k))) (sample ρ n) := by
  refine iIndepFun_pi (μ := fun _ : Fin n => ρ)
    (X := fun k g i => D k i (X k f g)) (fun k => Measurable.aemeasurable ?_)
  exact Measurable.of_eval fun i =>
    (hd k i).comp ((hx k).measurable.comp measurable_prodMk_left)

def bounds {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (D : ℤ → Ω → ℝ)
    (B : ℝ) (L : ℕ) : Prop :=
  (∀ i, Measurable (D i) ∧ (∀ᵐ g ∂P, |D i g| ≤ 4*B) ∧
    (∫ g, D i g ^ 2 ∂P) ≤ 4*B^2 / (2*(L:ℝ)+1)) ∧
  ∀ J : Finset ℤ, (∫ g, (∑ i ∈ J, D i g ^ 2)^2 ∂P) ≤ 96*B^4

lemma pull {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} {D : ℤ → Ω → ℝ} {B : ℝ} {L : ℕ}
    (h : bounds P D B L) {r : Ξ → Ω} (hr : MeasurePreserving r Q P) :
    bounds Q (fun i => D i ∘ r) B L := by
  constructor
  · intro i
    obtain ⟨hm,hb,hi⟩ := h.1 i
    exact ⟨hm.comp hr.measurable,hr.quasiMeasurePreserving.ae hb,
      (ramp_pull hr (hm.pow_const (2:ℕ)).aemeasurable).integral_eq.trans_le hi⟩
  · intro J
    have hm : Measurable (fun x => (∑ i ∈ J, D i x ^ 2)^2) :=
      (Finset.measurable_fun_sum _ fun i _ =>
        (h.1 i).1.pow_const (2:ℕ)).pow_const (2:ℕ)
    exact (ramp_pull hr hm.aemeasurable).integral_eq.trans_le (h.2 J)

end StripSiblings

end TetrominoDeposition.Cell
