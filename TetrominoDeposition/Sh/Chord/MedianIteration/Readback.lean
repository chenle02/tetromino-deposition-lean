/-
Le Chen. P:sh-chord A4b. Jointly measurable translated differences at a child. Book, Chapters
14 and 20. Adapted from Cell/StripReadbackMeas, StripShift and StripReadbackClosure.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Prefix
public import TetrominoDeposition.Cell.StripReadbackTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (SlideList endsBy select_meas rowMean stripAverage stripDiff throughStrip shifts
  move_rows_meas takeRows film_test stripAverage_bound StripInvariant winds_meas windSlides)

namespace Marked

variable {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]

variable {Z : Catalogue → ℝ} {B : ℝ}

lemma average_meas (a l : Time) (v : SlideList) (W L : ℕ) (hz : Measurable Z) :
    Measurable (uncurry fun f => stripAverage W L (Z ∘ readChild a l v f)) := by
  have hu := hz.comp (readChild_joint a l v)
  exact (Finset.measurable_fun_sum (shifts L) fun j _ =>
    hu.comp (measurable_fst.prodMk ((move_rows_meas (-(j*(W:ℤ)))).comp measurable_snd))).div_const _

lemma mean_meas {μ : Measure Catalogue} [IsProbabilityMeasure μ]
    {V : Film → Catalogue → ℝ} {Y : Film → Catalogue}
    (hm : Measurable (uncurry V)) (hy : Measurable Y) (S : Set ℤ) :
    Measurable (fun f => rowMean μ S (V f) (Y f)) := by
  have h : Measurable (fun p : Film × Catalogue => V p.1 (takeRows S (Y p.1) p.2)) :=
    hm.comp (measurable_fst.prodMk
      ((select_meas S).comp ((hy.comp measurable_fst).prodMk measurable_snd)))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma section_bound (hc : Inputs μ ρ frames flags)
    (a l : Time) (v : SlideList) (hz : Measurable Z)
    (hb : ∀ᵐ f ∂ρ, |Z (tape f)| ≤ 2*B) :
    ∀ᵐ f ∂ρ, ∀ᵐ x ∂ρ.map tape, |Z (readChild a l v f x)| ≤ 2*B := by
  have ht : MeasurePreserving tape ρ (ρ.map tape) := ⟨tape_meas, rfl⟩
  have h := (refreshChild_mp hc a l v).quasiMeasurePreserving.ae hb
  filter_upwards [Measure.ae_ae_of_ae_prod h] with f hf
  have hm : Measurable (fun x => Z (readChild a l v f x)) :=
    (hz.comp (readChild_joint a l v)).comp measurable_prodMk_left
  apply film_test ht (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const)
  filter_upwards [hf] with g hg
  rw [comp_apply, ← refreshChild_tape]
  exact hg

private lemma section_meas {V : Film → Catalogue → ℝ}
    (hm : Measurable (uncurry V)) (f : Film) : Measurable (V f) :=
  hm.comp (show Measurable (fun x : Catalogue => (f,x)) from measurable_prodMk_left)

lemma strips_invariant (hc : Inputs μ ρ frames flags) (W : ℕ) :
    StripInvariant (ρ.map tape) W := by
  intro j
  refine ⟨move_rows_meas _,?_⟩
  exact (Measure.map_map (move_rows_meas (-(j*(W:ℤ)))) tape_meas).trans
    (catalogue_input_shift hc _).map_eq

lemma stripReadback :
  ∀ (a l : Time) (v : SlideList), endsBy v l →
    ∀ (η : Measure Mark) (ρ : Measure Film) [IsProbabilityMeasure ρ],
      Inputs η ρ frames flags →
      let μ := ρ.map tape
      let X := refreshChild a l v
      let Y := fun f => windSlides v (resumeAt a (tape f))
      ∀ (W L : ℕ) (B : ℝ) (Z : Catalogue → ℝ),
        0 < W → 0 ≤ B → Measurable Z →
        (∀ᵐ f ∂ρ, |Z (tape f)| ≤ 2*B) →
        let U := fun f => Z ∘ readChild a l v f
        let V := fun f => stripAverage W L (U f)
        let D := fun (i : ℤ) f => stripDiff μ W (V f) i (Y f)
        Measurable (Function.uncurry V) ∧
        (∀ᵐ f ∂ρ, (∀ᵐ x ∂μ, |U f x| ≤ 2*B) ∧ (∀ᵐ x ∂μ, |V f x| ≤ 2*B)) ∧
        ∀ i : ℤ, Measurable (D i) ∧
          (∀ f g, D i (X f g) = stripDiff μ W (V f) i (tape g)) ∧
          ∀ᵐ f ∂ρ, ∃ A : Catalogue → ℝ, Measurable A ∧
            (∀ᵐ x ∂μ, |A x| ≤ 2*B) ∧
            ∀ᵐ g ∂ρ, D i (X f g) = stripDiff μ W A i (tape g) := by
  intro a l v hv α ρ _ hc μ X Y W L B Z _hw _hb hz hZ U V D
  have ht : MeasurePreserving tape ρ μ := ⟨tape_meas, rfl⟩
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff tape_meas.aemeasurable).mpr inferInstance
  have hs : StripInvariant μ W := by
    unfold μ
    exact strips_invariant hc W
  have hy : Measurable Y := (winds_meas v).comp ((resume_meas a).comp tape_meas)
  have hm : Measurable (uncurry V) := average_meas a l v W L hz
  have hV := section_meas (V := V) hm
  have hb : ∀ᵐ f ∂ρ, (∀ᵐ x ∂μ, |U f x| ≤ 2*B) ∧ (∀ᵐ x ∂μ, |V f x| ≤ 2*B) := by
    filter_upwards [section_bound hc a l v hz hZ] with f hf
    exact ⟨hf, stripAverage_bound (X := U f) hs L hf⟩
  refine ⟨hm, hb, fun i => ?_⟩
  have hd : Measurable (D i) :=
    (mean_meas (μ := μ) (V := V) (Y := Y) hm hy (throughStrip W i)).sub
      (mean_meas (μ := μ) (V := V) (Y := Y) hm hy (throughStrip W (i-1)))
  have he (f g : Film) : D i (X f g) = stripDiff μ W (V f) i (tape g) := by
    have eqrow (S : Set ℤ) : rowMean μ S (V (X f g)) (Y (X f g)) =
        rowMean μ S (V f) (tape g) := by
      unfold Y
      erw [show resumeAt a (tape (X f g)) = tape (MarkReplace.late a (X f g)) from rfl,
        ← tape_wind]
      exact row_read ht hv a W L Z f g S hV
    unfold D stripDiff
    rw [eqrow, eqrow]
  refine ⟨hd, he, ?_⟩
  filter_upwards [hb] with f hf
  exact ⟨V f, hV f, hf.2, Eventually.of_forall (he f)⟩

end Marked

end TetrominoDeposition.Sh.Link
